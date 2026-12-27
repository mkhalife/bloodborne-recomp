/* tools/recomp/tso_stack.h: conservative per-function escape and frame-depth analysis for
 * relaxing x86-TSO ordering on provably thread-private stack slots (BB_RECOMP_TSO=stack).
 *
 * Included by bbrecomp.c and tests/test_tso_stack.c. Expects Zydis/BbInsn types and RSP/RBP
 * register indices from cpu/cpu_internal.h. */
#ifndef BB_TSO_STACK_H
#define BB_TSO_STACK_H

#include <stddef.h>
#include <stdint.h>

#ifndef M
#define M(name) ZYDIS_MNEMONIC_##name
#endif

typedef struct {
    uint64_t off;
    BbInsn in;
} TsoInsn;

typedef struct {
    const TsoInsn *insns;
    size_t count;
    size_t start_idx;
} TsoPatchSpan;

typedef struct {
    int stack_private;    /* 1 iff neither RSP nor (when fp_valid) RBP escapes */
    int fp_valid;         /* 1 iff pure push rbp; mov rbp, rsp frame pointer holds */
    uint64_t frame_depth; /* bytes strictly below entry_rsp safe for [rsp + disp] (0 if unknown) */
} TsoStackInfo;

static inline int tso_has_target(const uint64_t *targets, size_t count, uint64_t off) {
    size_t lo = 0, hi = count;
    while (lo < hi) {
        const size_t mid = lo + (hi - lo) / 2;
        if (targets[mid] == off) return 1;
        if (targets[mid] < off) lo = mid + 1;
        else hi = mid;
    }
    return 0;
}

static inline int tso_is_out_of_func_jmp(uint64_t off, const BbInsn *in, uint64_t fn_start,
                                         uint64_t fn_end) {
    if (in->mnemonic != M(JMP) || in->count < 1 || in->op[0].type != OP_IMM) return 0;
    const uint64_t tgt = off + (uint64_t)in->op[0].disp;
    return tgt < fn_start || tgt >= fn_end;
}

static inline int tso_is_reg(const BbOp *op, int reg) {
    return op->type == OP_REG && op->kind == RK_GPR && op->reg == reg;
}

static inline int tso_is_mem_base_or_index(const BbOp *op, int reg) {
    return op->type == OP_MEM && (op->base == reg || op->index == reg);
}

static inline int tso_is_dangerous_insn(const BbInsn *in) {
    switch (in->mnemonic) {
    case M(INVALID): case M(ENTER): case M(SYSCALL): case M(INT): case M(INT3):
    case M(XLAT): case M(MASKMOVDQU): case M(VMASKMOVDQU):
    case M(MOVSB): case M(MOVSW): case M(MOVSD): case M(MOVSQ):
    case M(STOSB): case M(STOSW): case M(STOSD): case M(STOSQ):
    case M(LODSB): case M(LODSW): case M(LODSD): case M(LODSQ):
    case M(CMPSB): case M(CMPSW): case M(CMPSD): case M(CMPSQ):
    case M(SCASB): case M(SCASW): case M(SCASD): case M(SCASQ):
        /* Note: vector MOVSD (xmm, xmm/mem) is safe; only string MOVSD (no operands / non-vec)
         * accesses RSI/RDI implicitly. */
        if (in->mnemonic == M(MOVSD) &&
            ((in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_VEC) ||
             (in->count >= 2 && in->op[1].type == OP_REG && in->op[1].kind == RK_VEC)))
            return 0;
        return 1;
    default:
        return 0;
    }
}

static inline int tso_patch_starts_at(const TsoPatchSpan *patches, size_t patch_count, size_t idx) {
    for (size_t i = 0; i < patch_count; ++i)
        if (patches[i].start_idx == idx) return 1;
    return 0;
}

/* True iff list[start..] is a clean epilogue tail ending in RET or an out-of-function JMP without
 * touching [rsp+...] or [rbp+...] memory operands or hitting a live patch site. */
static inline int tso_is_epilogue_tail(const TsoInsn *list, size_t count, size_t start,
                                       const TsoPatchSpan *patches, size_t patch_count,
                                       uint64_t fn_start, uint64_t fn_end, int allow_rbp_ops) {
    for (size_t j = start; j < count; ++j) {
        if (j > start && list[j - 1].off + list[j - 1].in.length != list[j].off) return 0;
        if (tso_patch_starts_at(patches, patch_count, j)) return 0;
        const BbInsn *in = &list[j].in;
        const int m = in->mnemonic;
        if (m == M(RET) || tso_is_out_of_func_jmp(list[j].off, in, fn_start, fn_end)) return 1;
        if (m == M(NOP)) continue;
        if (m == M(POP) && in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
            in->op[0].size == 8) {
            if (in->op[0].reg == RSP) return 0;
            if (in->op[0].reg == RBP && !allow_rbp_ops) return 0;
            continue;
        }
        if (m == M(ADD) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
            in->op[1].type == OP_IMM) {
            if (in->op[1].disp < 0) return 0;
            continue;
        }
        if (allow_rbp_ops && m == M(MOV) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
            tso_is_reg(&in->op[1], RBP) && in->op[0].size == 8 && in->op[1].size == 8) {
            continue;
        }
        if (allow_rbp_ops && m == M(LEAVE)) continue;
        return 0;
    }
    return 0;
}

/* Checks a single instruction for stack-pointer escapes, invalidating RSP/RBP privacy rules.
 * Returns 0 if the instruction makes the entire function non-private. */
static inline int tso_check_insn_escape(const BbInsn *in, int is_prologue_push_rbp,
                                        int is_prologue_mov_rbp_rsp, int fp_candidate,
                                        int in_epilogue_tail, int is_patch, int *out_modifies_rsp) {
    const int m = in->mnemonic;
    if (tso_is_dangerous_insn(in)) return 0;
    if (m == M(PUSH) || m == M(POP) || m == M(LEAVE) ||
        m == M(PUSHF) || m == M(PUSHFD) || m == M(PUSHFQ) ||
        m == M(POPF) || m == M(POPFD) || m == M(POPFQ))
        *out_modifies_rsp = 1;
    for (int k = 0; k < in->count && k < 5; ++k) {
        const BbOp *op = &in->op[k];
        if (op->type == OP_AGEN) {
            if (op->base == RSP || op->index == RSP) return 0;
            if (fp_candidate && (op->base == RBP || op->index == RBP)) return 0;
            continue;
        }
        if (op->type == OP_MEM) {
            if (op->segment && (op->base == RSP || op->index == RSP ||
                                (fp_candidate && (op->base == RBP || op->index == RBP))))
                return 0;
            if ((in->lock || m == M(XCHG)) &&
                (tso_is_mem_base_or_index(op, RSP) ||
                 (fp_candidate && tso_is_mem_base_or_index(op, RBP))))
                return 0;
            continue;
        }
        if (tso_is_reg(op, RSP)) {
            if (k == 0 && op->size == 8 && (m == M(SUB) || m == M(ADD) || m == M(AND)) &&
                in->count >= 2 && in->op[1].type == OP_IMM) {
                *out_modifies_rsp = 1;
                continue;
            }
            if (is_prologue_mov_rbp_rsp && k == 1) continue;
            if (fp_candidate && !is_patch && in_epilogue_tail && k == 0 && m == M(MOV) &&
                in->count >= 2 && tso_is_reg(&in->op[1], RBP)) {
                *out_modifies_rsp = 1;
                continue;
            }
            return 0;
        }
        if (fp_candidate && tso_is_reg(op, RBP)) {
            if (is_prologue_push_rbp && k == 0) continue;
            if (is_prologue_mov_rbp_rsp && k == 0) continue;
            if (!is_patch && in_epilogue_tail &&
                ((m == M(POP) && k == 0) ||
                 (m == M(MOV) && k == 1 && tso_is_reg(&in->op[0], RSP)))) {
                continue;
            }
            return 0;
        }
    }
    if (m == M(LEAVE) && (!fp_candidate || is_patch || !in_epilogue_tail)) return 0;
    return 1;
}

static inline TsoStackInfo analyze_stack_frame(const TsoInsn *list, size_t count,
                                               const uint64_t *targets, size_t target_count,
                                               const TsoPatchSpan *patches, size_t patch_count,
                                               int computed_jump, uint64_t fn_start,
                                               uint64_t fn_end) {
    TsoStackInfo info = {0, 0, 0};
    if (!list || count == 0) return info;

    int fp_candidate = !computed_jump && count >= 2 &&
                       list[0].in.mnemonic == M(PUSH) && list[0].in.count >= 1 &&
                       tso_is_reg(&list[0].in.op[0], RBP) && list[0].in.op[0].size == 8 &&
                       list[1].in.mnemonic == M(MOV) && list[1].in.count >= 2 &&
                       tso_is_reg(&list[1].in.op[0], RBP) && tso_is_reg(&list[1].in.op[1], RSP) &&
                       list[1].in.op[0].size == 8 && list[1].in.op[1].size == 8 &&
                       !tso_has_target(targets, target_count, list[1].off) &&
                       !tso_patch_starts_at(patches, patch_count, 0) &&
                       !tso_patch_starts_at(patches, patch_count, 1);

    /* Walk prologue to compute fixed frame_depth for [rsp + disp] accesses. */
    size_t pro_end = 0;
    uint64_t pro_depth = 0;
    int pro_ok = !computed_jump;
    if (pro_ok) {
        for (size_t i = 0; i < count; ++i) {
            if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
            if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
            if (tso_patch_starts_at(patches, patch_count, i)) break;
            const BbInsn *in = &list[i].in;
            const int m = in->mnemonic;
            if (m == M(NOP)) { pro_end = i + 1; continue; }
            if (m == M(PUSH) && in->count >= 1 && in->op[0].size != 2 &&
                !tso_is_mem_base_or_index(&in->op[0], RSP)) {
                pro_depth += 8;
                pro_end = i + 1;
                continue;
            }
            if (fp_candidate && i == 1 && m == M(MOV) && in->count >= 2 &&
                tso_is_reg(&in->op[0], RBP) && tso_is_reg(&in->op[1], RSP) &&
                in->op[0].size == 8 && in->op[1].size == 8) {
                pro_end = i + 1;
                continue;
            }
            if (m == M(SUB) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
                in->op[0].size == 8 && in->op[1].type == OP_IMM && in->op[1].disp > 0 &&
                in->op[1].disp <= 0x100000) {
                pro_depth += (uint64_t)in->op[1].disp;
                pro_end = i + 1;
                break;
            }
            break;
        }
    }

    int frame_depth_ok = pro_ok && pro_depth > 0;
    for (size_t i = 0; i < count; ++i) {
        const int is_pro_push = fp_candidate && i == 0;
        const int is_pro_mov = fp_candidate && i == 1;
        const int in_tail = tso_is_epilogue_tail(list, count, i, patches, patch_count, fn_start,
                                                 fn_end, fp_candidate);
        int modifies_rsp = 0;
        if (!tso_check_insn_escape(&list[i].in, is_pro_push, is_pro_mov, fp_candidate, in_tail, 0,
                                   &modifies_rsp)) {
            return info; /* stack_private = 0 */
        }
        if (i >= pro_end && modifies_rsp && !in_tail) {
            frame_depth_ok = 0;
        }
    }
    for (size_t p = 0; p < patch_count; ++p) {
        for (size_t k = 0; k < patches[p].count; ++k) {
            int modifies_rsp = 0;
            if (!tso_check_insn_escape(&patches[p].insns[k].in, 0, 0, fp_candidate, 0, 1,
                                       &modifies_rsp)) {
                return info; /* stack_private = 0 */
            }
            if (modifies_rsp) frame_depth_ok = 0;
        }
    }

    info.stack_private = 1;
    info.fp_valid = fp_candidate;
    info.frame_depth = frame_depth_ok ? pro_depth : 0;
    return info;
}

static inline int tso_op_is_priv_stack(TsoStackInfo info, const BbOp *op) {
    if (!info.stack_private || op->type != OP_MEM || op->segment || op->index != 0xff || op->size == 0)
        return 0;
    if (op->base == RBP && info.fp_valid) {
        const int64_t d = op->disp;
        return d < 0 && d >= -0x1000000 && d + (int64_t)op->size <= 0;
    }
    if (op->base == RSP && info.frame_depth > 0) {
        const int64_t d = op->disp;
        return d >= 0 && (uint64_t)d + (uint64_t)op->size <= info.frame_depth;
    }
    return 0;
}

#endif /* BB_TSO_STACK_H */
