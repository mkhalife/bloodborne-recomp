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
    int stack_private;           /* 1 iff neither RSP nor (when fp_valid) RBP escapes */
    int fp_valid;                /* 1 iff pure push rbp; mov rbp, rsp frame pointer holds */
    uint64_t frame_depth;        /* bytes strictly below entry_rsp safe for [rsp + disp] (0 if unknown) */
    int callee_save_private;     /* 1 iff prologue callee-saved PUSH / epilogue POP/LEAVE area never escapes */
    int callee_save_fp;          /* 1 iff callee_save_private uses pure push rbp; mov rbp, rsp FP */
    size_t pro_push_end;         /* index past contiguous prologue callee-saved PUSHes (0 if none) */
    uint64_t callee_saved_bytes; /* bytes pushed after push rbp; mov rbp, rsp (or from entry_rsp if frameless) */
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

static inline int tso_is_gpr64(const BbOp *op) {
    return op->type == OP_REG && op->kind == RK_GPR && op->size == 8;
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

/* True iff list[jmp_idx] is an epilogue indirect tail-call (e.g., `pop rbp; jmp rax` or
 * `leave; jmp rax`, optionally with contiguous non-target NOP/POP r64/ADD rsp,imm>=0 between the
 * restore and the jump) with no branch target entering strictly inside the suffix. */
static inline int tso_is_epilogue_indirect_tail_at(const TsoInsn *list, size_t count, size_t jmp_idx,
                                                   const uint64_t *targets, size_t target_count) {
    if (!list || jmp_idx == 0 || jmp_idx >= count) return 0;
    const BbInsn *j = &list[jmp_idx].in;
    if (j->mnemonic != M(JMP) || j->count < 1 || !tso_is_gpr64(&j->op[0])) return 0;
    const int tgt_reg = j->op[0].reg;
    if (tgt_reg == RSP || tgt_reg == RBP) return 0;
    if (tso_has_target(targets, target_count, list[jmp_idx].off)) return 0;
    for (size_t k = jmp_idx; k-- > 0;) {
        if (list[k].off + list[k].in.length != list[k + 1].off) return 0;
        const BbInsn *in = &list[k].in;
        const int m = in->mnemonic;
        if (m == M(LEAVE)) return 1;
        if (m == M(POP) && in->count >= 1 && tso_is_gpr64(&in->op[0])) {
            const int r = in->op[0].reg;
            if (r == RSP || r == tgt_reg) return 0;
            if (r == RBP) return 1;
        } else if (m == M(NOP)) {
            /* allowed */
        } else if (m == M(ADD) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
                   in->op[0].size == 8 && in->op[1].type == OP_IMM && in->op[1].disp >= 0) {
            /* allowed */
        } else {
            return 0;
        }
        if (tso_has_target(targets, target_count, list[k].off)) return 0;
    }
    return 0;
}

/* True iff `in` is `lea rsp, [rbp - callee_saved_bytes]` (no index, no segment, 64-bit). */
static inline int tso_is_lea_rsp_rbp_cs(const BbInsn *in, uint64_t callee_saved_bytes) {
    return !in->lock && in->mnemonic == M(LEA) && in->count == 2 &&
           tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
           in->op[1].type == OP_AGEN && in->op[1].base == RBP &&
           in->op[1].index == 0xff && !in->op[1].segment &&
           callee_saved_bytes <= 0x1000000u &&
           in->op[1].disp == -(int64_t)callee_saved_bytes;
}

/* True iff list[start..] is a clean epilogue tail ending in RET, an out-of-function JMP, or a
 * complete-restore indirect tail-call (`pop rbp; jmp reg` / `leave; jmp reg`) without touching
 * [rsp+...] or [rbp+...] memory operands or hitting a live patch site. When allow_rbp_ops is set,
 * `lea rsp, [rbp - callee_saved_bytes]` is also accepted before RBP is restored. */
static inline int tso_is_epilogue_tail_cs(const TsoInsn *list, size_t count, size_t start,
                                          const TsoPatchSpan *patches, size_t patch_count,
                                          const uint64_t *targets, size_t target_count,
                                          uint64_t fn_start, uint64_t fn_end, int allow_rbp_ops,
                                          uint64_t callee_saved_bytes) {
    int saw_rbp_restore = 0;
    int rbp_dead = 0;
    uint32_t popped_regs = 0;
    for (size_t j = start; j < count; ++j) {
        if (j > start && list[j - 1].off + list[j - 1].in.length != list[j].off) return 0;
        if (tso_patch_starts_at(patches, patch_count, j)) return 0;
        const BbInsn *in = &list[j].in;
        const int m = in->mnemonic;
        if (m == M(RET) || tso_is_out_of_func_jmp(list[j].off, in, fn_start, fn_end)) return 1;
        if (m == M(JMP) && in->count >= 1 && tso_is_gpr64(&in->op[0])) {
            const int r = in->op[0].reg;
            if (!allow_rbp_ops || !saw_rbp_restore || r == RSP || r == RBP) return 0;
            if (popped_regs & (1u << r)) return 0;
            if (j > start && tso_has_target(targets, target_count, list[j].off)) return 0;
            return 1;
        }
        if (m == M(NOP)) {
            if (j > start && tso_has_target(targets, target_count, list[j].off)) saw_rbp_restore = 0;
            continue;
        }
        if (m == M(POP) && in->count >= 1 && tso_is_gpr64(&in->op[0])) {
            const int r = in->op[0].reg;
            if (r == RSP) return 0;
            if (r == RBP && allow_rbp_ops) { saw_rbp_restore = 1; rbp_dead = 1; }
            popped_regs |= 1u << r;
            continue;
        }
        if (m == M(ADD) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
            in->op[1].type == OP_IMM) {
            if (in->op[1].disp < 0) return 0;
            continue;
        }
        if (allow_rbp_ops && !rbp_dead && m == M(MOV) && in->count >= 2 &&
            tso_is_reg(&in->op[0], RSP) && tso_is_reg(&in->op[1], RBP) &&
            in->op[0].size == 8 && in->op[1].size == 8) {
            continue;
        }
        if (allow_rbp_ops && !rbp_dead && tso_is_lea_rsp_rbp_cs(in, callee_saved_bytes)) {
            continue;
        }
        if (allow_rbp_ops && !rbp_dead && m == M(LEAVE)) {
            saw_rbp_restore = 1;
            rbp_dead = 1;
            popped_regs |= 1u << RBP;
            continue;
        }
        return 0;
    }
    return 0;
}

static inline int tso_is_epilogue_tail(const TsoInsn *list, size_t count, size_t start,
                                       const TsoPatchSpan *patches, size_t patch_count,
                                       const uint64_t *targets, size_t target_count,
                                       uint64_t fn_start, uint64_t fn_end, int allow_rbp_ops) {
    return tso_is_epilogue_tail_cs(list, count, start, patches, patch_count, targets, target_count,
                                   fn_start, fn_end, allow_rbp_ops, 0);
}

/* Checks a single instruction for stack-pointer escapes, invalidating RSP/RBP privacy rules.
 * Sets *out_cs_ok = 0 if the instruction breaks callee_save_private (allows OP_AGEN [rbp + disp]
 * strictly below the callee-saved push area: disp < -(int64_t)callee_saved_bytes && disp >= -0x1000000,
 * while still rejecting RSP escapes, lock/xchg/segment/dangerous ops, and non-prologue/epilogue
 * PUSH/POP).
 * Returns 0 if the instruction makes the entire function non-private (stack_private = 0). */
static inline int tso_check_insn_escape(const BbInsn *in, int is_prologue_push_rbp,
                                        int is_prologue_mov_rbp_rsp, int fp_candidate,
                                        int in_epilogue_tail, int is_patch,
                                        int in_pro_push, uint64_t callee_saved_bytes,
                                        int *out_modifies_rsp, int *out_cs_ok) {
    const int m = in->mnemonic;
    if (tso_is_dangerous_insn(in)) { *out_cs_ok = 0; return 0; }
    if (fp_candidate && !is_patch && in_epilogue_tail &&
        tso_is_lea_rsp_rbp_cs(in, callee_saved_bytes)) {
        *out_modifies_rsp = 1;
        return 1;
    }
    if (m == M(PUSHF) || m == M(PUSHFD) || m == M(PUSHFQ) ||
        m == M(POPF) || m == M(POPFD) || m == M(POPFQ)) {
        *out_modifies_rsp = 1;
        *out_cs_ok = 0;
    } else if (m == M(PUSH)) {
        *out_modifies_rsp = 1;
        if (!in_pro_push || is_patch) *out_cs_ok = 0;
    } else if (m == M(POP)) {
        *out_modifies_rsp = 1;
        if (!in_epilogue_tail || is_patch) *out_cs_ok = 0;
    } else if (m == M(LEAVE)) {
        *out_modifies_rsp = 1;
    }
    int full_ok = 1;
    for (int k = 0; k < in->count && k < 5; ++k) {
        const BbOp *op = &in->op[k];
        if (op->type == OP_AGEN) {
            if (op->base == RSP || op->index == RSP) { *out_cs_ok = 0; return 0; }
            if (fp_candidate && (op->base == RBP || op->index == RBP)) {
                full_ok = 0;
                if (op->base != RBP || op->index != 0xff ||
                    op->disp >= -(int64_t)callee_saved_bytes || op->disp < -0x1000000) {
                    *out_cs_ok = 0;
                }
            }
            continue;
        }
        if (op->type == OP_MEM) {
            if (op->segment && (op->base == RSP || op->index == RSP ||
                                (fp_candidate && (op->base == RBP || op->index == RBP)))) {
                *out_cs_ok = 0;
                return 0;
            }
            if ((in->lock || m == M(XCHG)) &&
                (tso_is_mem_base_or_index(op, RSP) ||
                 (fp_candidate && tso_is_mem_base_or_index(op, RBP)))) {
                *out_cs_ok = 0;
                return 0;
            }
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
            *out_cs_ok = 0;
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
            *out_cs_ok = 0;
            return 0;
        }
    }
    if (m == M(LEAVE) && (!fp_candidate || is_patch || !in_epilogue_tail)) {
        *out_cs_ok = 0;
        return 0;
    }
    return full_ok;
}

static inline TsoStackInfo analyze_stack_frame(const TsoInsn *list, size_t count,
                                               const uint64_t *targets, size_t target_count,
                                               const TsoPatchSpan *patches, size_t patch_count,
                                               int computed_jump, uint64_t fn_start,
                                               uint64_t fn_end) {
    TsoStackInfo info = {0, 0, 0, 0, 0, 0, 0};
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

    /* Walk contiguous prologue callee-saved GPR PUSHes (stops at SUB/AND/etc., branch target, or patch). */
    size_t pro_push_end = 0;
    uint64_t callee_saved_bytes = 0;
    int saw_any_push = 0;
    if (!computed_jump) {
        size_t start_i = 0;
        if (fp_candidate) {
            pro_push_end = 2;
            saw_any_push = 1;
            start_i = 2;
        }
        for (size_t i = start_i; i < count; ++i) {
            if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
            if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
            if (tso_patch_starts_at(patches, patch_count, i)) break;
            const BbInsn *in = &list[i].in;
            if (in->mnemonic == M(NOP)) { pro_push_end = i + 1; continue; }
            if (in->mnemonic == M(PUSH) && in->count >= 1 && tso_is_gpr64(&in->op[0]) &&
                in->op[0].reg != RSP) {
                callee_saved_bytes += 8;
                saw_any_push = 1;
                pro_push_end = i + 1;
                continue;
            }
            break;
        }
    }

    /* Walk prologue to compute fixed frame_depth for [rsp + disp] accesses. */
    size_t pro_end = 0;
    uint64_t pro_depth = 0;
    int pro_ok = !computed_jump;
    if (pro_ok) {
        int saw_and_align = 0;
        for (size_t i = 0; i < count; ++i) {
            if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
            if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
            if (tso_patch_starts_at(patches, patch_count, i)) break;
            const BbInsn *in = &list[i].in;
            const int m = in->mnemonic;
            if (m == M(NOP)) { pro_end = i + 1; continue; }
            if (!saw_and_align && m == M(PUSH) && in->count >= 1 && in->op[0].size != 2 &&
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
            /* AVX/SIMD-aligned FP prologue: `and rsp, -ALIGN` (single time, before SUB rsp).
             * Reset pro_depth so alignment padding [0, ALIGN-1] is never claimed; only a
             * subsequent `sub rsp, imm` sets frame_depth strictly below rsp_after_and. */
            if (fp_candidate && !saw_and_align && m == M(AND) && in->count >= 2 &&
                tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
                in->op[1].type == OP_IMM && in->op[1].disp <= -16 &&
                in->op[1].disp >= -4096 &&
                ((uint64_t)(-in->op[1].disp) & ((uint64_t)(-in->op[1].disp) - 1)) == 0) {
                saw_and_align = 1;
                pro_depth = 0;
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

    int full_ok = 1;
    int cs_ok = !computed_jump && saw_any_push;
    int frame_depth_ok = pro_ok && pro_depth > 0;
    for (size_t i = 0; i < count; ++i) {
        const int is_pro_push = fp_candidate && i == 0;
        const int is_pro_mov = fp_candidate && i == 1;
        const int in_pro_push = i < pro_push_end;
        const int in_tail = tso_is_epilogue_tail_cs(list, count, i, patches, patch_count,
                                                    targets, target_count, fn_start, fn_end,
                                                    fp_candidate, callee_saved_bytes);
        int modifies_rsp = 0;
        if (!tso_check_insn_escape(&list[i].in, is_pro_push, is_pro_mov, fp_candidate, in_tail,
                                   0, in_pro_push, callee_saved_bytes, &modifies_rsp, &cs_ok)) {
            full_ok = 0;
        }
        if (i >= pro_end && modifies_rsp && !in_tail) {
            frame_depth_ok = 0;
        }
        if (!full_ok && !cs_ok) return info;
    }
    for (size_t p = 0; p < patch_count; ++p) {
        for (size_t k = 0; k < patches[p].count; ++k) {
            int modifies_rsp = 0;
            if (!tso_check_insn_escape(&patches[p].insns[k].in, 0, 0, fp_candidate, 0, 1,
                                       0, callee_saved_bytes, &modifies_rsp, &cs_ok)) {
                full_ok = 0;
            }
            if (modifies_rsp) frame_depth_ok = 0;
            if (!full_ok && !cs_ok) return info;
        }
    }

    if (full_ok) {
        info.stack_private = 1;
        info.fp_valid = fp_candidate;
        info.frame_depth = frame_depth_ok ? pro_depth : 0;
    }
    if (cs_ok) {
        info.callee_save_private = 1;
        info.callee_save_fp = fp_candidate;
        info.pro_push_end = pro_push_end;
        info.callee_saved_bytes = callee_saved_bytes;
    }
    return info;
}

static inline int tso_is_callee_save_insn(TsoStackInfo info, const TsoInsn *list, size_t count,
                                          size_t idx, const TsoPatchSpan *patches,
                                          size_t patch_count, const uint64_t *targets,
                                          size_t target_count, uint64_t fn_start, uint64_t fn_end) {
    if (!info.callee_save_private || idx >= count) return 0;
    const BbInsn *in = &list[idx].in;
    if (in->mnemonic == M(PUSH) && idx < info.pro_push_end && in->count >= 1 &&
        tso_is_gpr64(&in->op[0]) && in->op[0].reg != RSP)
        return 1;
    if (in->mnemonic == M(LEAVE) && info.callee_save_fp &&
        tso_is_epilogue_tail_cs(list, count, idx, patches, patch_count, targets, target_count,
                                fn_start, fn_end, info.callee_save_fp, info.callee_saved_bytes))
        return 1;
    if (in->mnemonic == M(POP) && in->count >= 1 && tso_is_gpr64(&in->op[0]) &&
        in->op[0].reg != RSP &&
        tso_is_epilogue_tail_cs(list, count, idx, patches, patch_count, targets, target_count,
                                fn_start, fn_end, info.callee_save_fp, info.callee_saved_bytes)) {
        if (info.callee_save_fp && in->op[0].reg == RBP) return 1;
        /* Count the contiguous POP run (no intervening ADD rsp / MOV rsp,rbp / patches) to verify
         * it matches the prologue callee-save push count so escaped locals popped before `pop rbp`
         * or `ret` are never relaxed. */
        const uint64_t expected = info.callee_saved_bytes / 8;
        uint64_t run_pops = 1;
        for (size_t k = idx; k-- > 0;) {
            if (list[k].off + list[k].in.length != list[k + 1].off) break;
            if (tso_patch_starts_at(patches, patch_count, k)) break;
            const BbInsn *pk = &list[k].in;
            if (pk->mnemonic == M(NOP)) continue;
            if (pk->mnemonic == M(POP) && pk->count >= 1 && tso_is_gpr64(&pk->op[0]) &&
                pk->op[0].reg != RSP && !(info.callee_save_fp && pk->op[0].reg == RBP)) {
                ++run_pops;
                continue;
            }
            break;
        }
        int saw_end = 0;
        for (size_t k = idx + 1; k < count; ++k) {
            if (list[k - 1].off + list[k - 1].in.length != list[k].off) return 0;
            if (tso_patch_starts_at(patches, patch_count, k)) return 0;
            const BbInsn *pk = &list[k].in;
            if (pk->mnemonic == M(NOP)) continue;
            if (info.callee_save_fp) {
                if (pk->mnemonic == M(POP) && pk->count >= 1 && tso_is_gpr64(&pk->op[0])) {
                    if (pk->op[0].reg == RBP) { saw_end = 1; break; }
                    if (pk->op[0].reg == RSP) return 0;
                    ++run_pops;
                    continue;
                }
                return 0;
            } else {
                if (pk->mnemonic == M(RET) ||
                    tso_is_out_of_func_jmp(list[k].off, pk, fn_start, fn_end)) {
                    saw_end = 1;
                    break;
                }
                if (pk->mnemonic == M(POP) && pk->count >= 1 && tso_is_gpr64(&pk->op[0]) &&
                    pk->op[0].reg != RSP) {
                    ++run_pops;
                    continue;
                }
                return 0;
            }
        }
        return saw_end && run_pops == expected;
    }
    return 0;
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
