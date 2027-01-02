/* tools/recomp/tso_stack.h: conservative per-function escape and frame-depth analysis for
 * relaxing x86-TSO ordering on provably thread-private stack slots (BB_RECOMP_TSO=stack).
 *
 * Included by bbrecomp.c and tests/test_tso_stack.c. Expects Zydis/BbInsn types and RSP/RBP
 * register indices from cpu/cpu_internal.h. */
#ifndef BB_TSO_STACK_H
#define BB_TSO_STACK_H

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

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
    int is_leaf;                 /* 1 iff zero CALLs, zero body PUSH/POP/SUB rsp, no tail-call with rsp != entry_rsp */
    int leaf_lea_private;        /* 1 iff stack_private was granted via leaf non-escaping LEA taint analysis */
    int has_priv_spill_band;     /* 1 iff [spill_lo, spill_hi) relative to spill_use_rbp?RBP:RSP is provably private */
    int spill_use_rbp;           /* 1 iff spill band is RBP-relative; 0 iff RSP-relative */
    int64_t spill_lo;            /* inclusive lower displacement of private spill band */
    int64_t spill_hi;            /* exclusive upper displacement of private spill band */
    int canary_prologue_plain;   /* only the verified entry MOV at canary_store_off */
    uint64_t canary_store_off;
    int has_canary_slot;         /* 1 iff [canary_disp, canary_disp+8) is a write-once __stack_chk_guard slot */
    int canary_use_rbp;          /* 1 iff canary slot is RBP-relative; 0 iff RSP-relative */
    int64_t canary_disp;         /* signed displacement of the canary slot */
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

static inline int tso_is_hard_dangerous_insn(const BbInsn *in) {
    switch (in->mnemonic) {
    case M(INVALID): case M(ENTER): case M(SYSCALL): case M(INT): case M(INT3):
    case M(XLAT): case M(MASKMOVDQU): case M(VMASKMOVDQU):
        return 1;
    default:
        return 0;
    }
}

/* Returns 0 if not a string op, 1=STOS*, 2=MOVS*, 3=CMPS*|SCAS*, 4=LODS*.
 * Sets *out_size to operand width in bytes (1, 2, 4, or 8). */
static inline int tso_is_string_kind(const BbInsn *in, int *out_size) {
    int kind = 0, sz = 0;
    switch (in->mnemonic) {
    case M(STOSB): kind = 1; sz = 1; break;
    case M(STOSW): kind = 1; sz = 2; break;
    case M(STOSD): kind = 1; sz = 4; break;
    case M(STOSQ): kind = 1; sz = 8; break;
    case M(MOVSB): kind = 2; sz = 1; break;
    case M(MOVSW): kind = 2; sz = 2; break;
    case M(MOVSD):
        /* Vector MOVSD (xmm, xmm/mem) is safe; only string MOVSD accesses RSI/RDI implicitly. */
        if ((in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_VEC) ||
            (in->count >= 2 && in->op[1].type == OP_REG && in->op[1].kind == RK_VEC))
            return 0;
        kind = 2; sz = 4; break;
    case M(MOVSQ): kind = 2; sz = 8; break;
    case M(CMPSB): case M(SCASB): kind = 3; sz = 1; break;
    case M(CMPSW): case M(SCASW): kind = 3; sz = 2; break;
    case M(CMPSD): case M(SCASD): kind = 3; sz = 4; break;
    case M(CMPSQ): case M(SCASQ): kind = 3; sz = 8; break;
    case M(LODSB): kind = 4; sz = 1; break;
    case M(LODSW): kind = 4; sz = 2; break;
    case M(LODSD): kind = 4; sz = 4; break;
    case M(LODSQ): kind = 4; sz = 8; break;
    default: return 0;
    }
    if (out_size) *out_size = sz;
    return kind;
}

static inline int tso_is_string_insn(const BbInsn *in) {
    return tso_is_string_kind(in, NULL) != 0;
}

static inline int tso_is_dangerous_insn(const BbInsn *in) {
    return tso_is_hard_dangerous_insn(in) || tso_is_string_insn(in);
}

static inline int tso_patch_starts_at(const TsoPatchSpan *patches, size_t patch_count, size_t idx) {
    for (size_t i = 0; i < patch_count; ++i)
        if (patches[i].start_idx == idx) return 1;
    return 0;
}

static inline int tso_has_index(const BbOp *op) {
    return op->index != 0xff;
}

/* Returns 1 if `j` is an eligible indirect tail-call jump (`jmp r64` or non-indexed 8-byte
 * `jmp [base+disp]` with no segment and base != RSP/RBP). Sets *out_reg to the GPR (0..15)
 * or -1 for RIP-relative/absolute memory targets. */
static inline int tso_indirect_tail_target(const BbInsn *j, int *out_reg, int *out_is_mem) {
    if (!j || j->mnemonic != M(JMP) || j->count < 1) return 0;
    const BbOp *op = &j->op[0];
    if (tso_is_gpr64(op)) {
        if (op->reg == RSP || op->reg == RBP) return 0;
        if (out_reg) *out_reg = op->reg;
        if (out_is_mem) *out_is_mem = 0;
        return 1;
    }
    if (op->type == OP_MEM && !op->segment && !tso_has_index(op) && op->size == 8 &&
        op->base != RSP && op->base != RBP) {
        if (op->base == 0xfe || op->base == 0xff) {
            if (out_reg) *out_reg = -1;
        } else if (op->base < 16) {
            if (out_reg) *out_reg = op->base;
        } else {
            return 0;
        }
        if (out_is_mem) *out_is_mem = 1;
        return 1;
    }
    return 0;
}

/* True iff list[jmp_idx] is an epilogue indirect tail-call (`pop rbp; jmp target`,
 * `leave; jmp target`, or for non-indexed memory targets frameless `add rsp, N; jmp [base+disp]`,
 * optionally with contiguous non-target NOP/POP r64/ADD rsp,imm>=0 between the restore and the
 * jump). Rejects indexed memory jumps and any target/base register popped in the epilogue. */
static inline int tso_is_epilogue_indirect_tail_at(const TsoInsn *list, size_t count, size_t jmp_idx,
                                                   const uint64_t *targets, size_t target_count) {
    if (!list || jmp_idx == 0 || jmp_idx >= count) return 0;
    const BbInsn *j = &list[jmp_idx].in;
    int tgt_reg = -1, is_mem = 0;
    if (!tso_indirect_tail_target(j, &tgt_reg, &is_mem)) return 0;
    if (tso_has_target(targets, target_count, list[jmp_idx].off)) return 0;
    const int is_fp_prologue = count >= 2 &&
        list[0].in.mnemonic == M(PUSH) && list[0].in.count >= 1 &&
        tso_is_reg(&list[0].in.op[0], RBP) && list[0].in.op[0].size == 8 &&
        list[1].in.mnemonic == M(MOV) && list[1].in.count >= 2 &&
        tso_is_reg(&list[1].in.op[0], RBP) && tso_is_reg(&list[1].in.op[1], RSP) &&
        list[1].in.op[0].size == 8 && list[1].in.op[1].size == 8;
    int saw_add_rsp = 0;
    int saw_rbp_restore = 0;
    for (size_t k = jmp_idx; k-- > 0;) {
        if (list[k].off + list[k].in.length != list[k + 1].off) break;
        const BbInsn *in = &list[k].in;
        const int m = in->mnemonic;
        if (m == M(LEAVE)) {
            saw_rbp_restore = 1;
        } else if (m == M(POP) && in->count >= 1 && tso_is_gpr64(&in->op[0])) {
            const int r = in->op[0].reg;
            if (r == RSP || (tgt_reg >= 0 && r == tgt_reg)) return 0;
            if (r == RBP) saw_rbp_restore = 1;
        } else if (m == M(NOP)) {
            /* allowed */
        } else if (m == M(ADD) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
                   in->op[0].size == 8 && in->op[1].type == OP_IMM && in->op[1].disp >= 0) {
            if (in->op[1].disp > 0) saw_add_rsp = 1;
        } else {
            break;
        }
        if (tso_has_target(targets, target_count, list[k].off)) break;
    }
    if (saw_rbp_restore) return 1;
    return is_mem && saw_add_rsp && !is_fp_prologue;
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
    int saw_add_rsp = 0;
    int rbp_dead = 0;
    uint32_t popped_regs = 0;
    for (size_t j = start; j < count; ++j) {
        if (j > start && list[j - 1].off + list[j - 1].in.length != list[j].off) return 0;
        if (tso_patch_starts_at(patches, patch_count, j)) return 0;
        const BbInsn *in = &list[j].in;
        const int m = in->mnemonic;
        if (m == M(RET) || tso_is_out_of_func_jmp(list[j].off, in, fn_start, fn_end)) return 1;
        int tgt_reg = -1, is_mem = 0;
        if (tso_indirect_tail_target(in, &tgt_reg, &is_mem)) {
            if (allow_rbp_ops) {
                if (!saw_rbp_restore) return 0;
            } else {
                if (!is_mem || !saw_add_rsp) return 0;
            }
            if (tgt_reg >= 0 && (popped_regs & (1u << tgt_reg))) return 0;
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
            if (in->op[1].disp > 0) saw_add_rsp = 1;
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

static inline int tso_find_insn(const TsoInsn *list, size_t count, uint64_t off, size_t *out_idx) {
    size_t lo = 0, hi = count;
    while (lo < hi) {
        const size_t mid = lo + (hi - lo) / 2;
        if (list[mid].off == off) { *out_idx = mid; return 1; }
        if (list[mid].off < off) lo = mid + 1;
        else hi = mid;
    }
    return 0;
}

static inline int tso_is_cond_branch(int m) {
    switch (m) {
    case M(JO): case M(JNO): case M(JB): case M(JNB): case M(JZ): case M(JNZ): case M(JBE): case M(JNBE):
    case M(JS): case M(JNS): case M(JP): case M(JNP): case M(JL): case M(JNL): case M(JLE): case M(JNLE):
    case M(JRCXZ): case M(JECXZ): case M(LOOP): case M(LOOPE): case M(LOOPNE):
        return 1;
    default:
        return 0;
    }
}

static inline int tso_is_cmov(int m) {
    switch (m) {
    case M(CMOVO): case M(CMOVNO): case M(CMOVB): case M(CMOVNB): case M(CMOVZ): case M(CMOVNZ):
    case M(CMOVBE): case M(CMOVNBE): case M(CMOVS): case M(CMOVNS): case M(CMOVP): case M(CMOVNP):
    case M(CMOVL): case M(CMOVNL): case M(CMOVLE): case M(CMOVNLE):
        return 1;
    default:
        return 0;
    }
}

static inline int tso_is_gpr_tainted(uint16_t taint, const BbOp *op) {
    return op->type == OP_REG && op->kind == RK_GPR && op->reg < 16 && ((taint >> op->reg) & 1u);
}

/* Interprocedural callee parameter non-escape summary:
 * bits 0..5 correspond to SysV integer argument registers {RDI, RSI, RDX, RCX, R8, R9}; bit k is 1
 * iff the callee never escapes parameter k (never stores it as a memory value, returns it, moves it
 * to a vector reg, or passes it to an escaping parameter of another call).
 * TSO_CALLEE_RET_ARG0 indicates the callee may return parameter 0 (RDI) in RAX (e.g., memcpy,
 * memset, memmove), so callers taint RAX after the call iff RDI was tainted before it. */
enum { TSO_CALLEE_RET_ARG0 = 1u << 6 };
typedef uint8_t (*TsoCalleeNoEscapeFn)(uint64_t target, void *ctx);
/* Upper bound on incoming caller stack-argument bytes [entry_rsp + 8, entry_rsp + 8 + N) read by
 * `target` (including transitive tail callees), or UINT32_MAX if unknown / unbounded. */
typedef uint32_t (*TsoCalleeStackArgFn)(uint64_t target, void *ctx);

static inline int tso_slot_find(const int64_t *slot_offs, int slot_count, int64_t off) {
    for (int s = 0; s < slot_count; ++s)
        if (slot_offs[s] == off) return s;
    return -1;
}

static inline int tso_slot_find_or_add(int64_t *slot_offs, int *slot_count, int64_t off) {
    const int idx = tso_slot_find(slot_offs, *slot_count, off);
    if (idx >= 0) return idx;
    if (*slot_count >= 64) return -1;
    const int nidx = (*slot_count)++;
    slot_offs[nidx] = off;
    return nidx;
}

/* Convert a clean memory operand into a signed [start_off, end_off) interval in the active
 * spill-slot coordinate space (RBP-relative when use_rbp_slots; RSP-relative when use_rsp_slots).
 * Returns 1 if exact interval determined, 0 otherwise (including RBP-relative operands when
 * use_rsp_slots is active, so AVX-aligned RBP/RSP bases are never conflated). */
static inline int tso_mem_slot_range(const BbOp *op, int use_rbp_slots, int use_rsp_slots,
                                     uint64_t frame_bottom, int64_t *out_lo, int64_t *out_hi) {
    if (op->type != OP_MEM || op->segment || op->index != 0xff || op->size == 0) return 0;
    if (op->disp < -0x1000000 || op->disp > 0x1000000) return 0;
    if (use_rbp_slots) {
        if (op->base == RBP) {
            *out_lo = op->disp;
            *out_hi = op->disp + (int64_t)op->size;
            return 1;
        }
        if (op->base == RSP) {
            const int64_t rbp_off = -(int64_t)frame_bottom + op->disp;
            *out_lo = rbp_off;
            *out_hi = rbp_off + (int64_t)op->size;
            return 1;
        }
        return 0;
    }
    if (use_rsp_slots && op->base == RSP) {
        *out_lo = op->disp;
        *out_hi = op->disp + (int64_t)op->size;
        return 1;
    }
    return 0;
}

static inline int tso_range_overlaps_tainted_slot(int64_t lo, int64_t hi, uint64_t slot_t,
                                                  const int64_t *slot_offs, int slot_count) {
    while (slot_t) {
        const int s = __builtin_ctzll(slot_t);
        slot_t &= slot_t - 1;
        if (s >= slot_count) continue;
        const int64_t s_lo = slot_offs[s];
        const int64_t s_hi = s_lo + 8;
        if (lo < s_hi && hi > s_lo) return 1;
    }
    return 0;
}

/* Walk backwards only through instructions with known GPR side effects.
 * A masked-zero shift count is not evidence of a write. */
static inline int tso_index_zero_extended(const TsoInsn *list, size_t i, int reg,
                                           const uint64_t *targets, size_t target_count,
                                           const uint64_t *jt_targets, size_t jt_count) {
    if (reg >= 16 || reg == RSP || (jt_count && !jt_targets)) return 0;
    while (i) {
        if (tso_has_target(targets, target_count, list[i].off)) return 0;
        for (size_t j = 0; j < jt_count; ++j)
            if (jt_targets[j] == list[i].off) return 0;
        const TsoInsn *prev = &list[i - 1];
        if (prev->off + prev->in.length != list[i].off) return 0;
        --i;
        const BbInsn *in = &prev->in;
        const int m = in->mnemonic;
        if (m == M(NOP) || m == M(TEST) || m == M(CMP)) continue;
        if (in->count != 2 || !(m == M(MOV) || m == M(MOVZX) || m == M(AND) ||
                                m == M(SHL) || m == M(SHR) || m == M(LEA))) return 0;
        if (!tso_is_reg(&in->op[0], reg)) continue;
        if (m == M(MOVZX) && in->op[0].size == 8 && in->op[1].size <= 4) return 1;
        if (in->op[0].size != 4) return 0;
        return m == M(MOV) || m == M(MOVZX) ||
               (in->op[1].type == OP_IMM && (m == M(AND) ||
                ((m == M(SHL) || m == M(SHR)) && (in->op[1].disp & 31))));
    }
    return 0;
}

/* In band mode join all stack LEAs in one fixed point. Repeated (base,disp)
 * seeds have the same bound, but every defining instruction must still taint.
 * A copied/derived register conservatively inherits the lowest seed. */
typedef struct {
    int64_t lowest, direct[16];
    uint16_t derived, escaped;
    int escape_all;
    const uint64_t *targets;
    size_t target_count;
} TsoBandSeeds;

/* Conservative forward GPR + private-stack spill taint tracking.
 * When `callee_noescape` is NULL, behaves as strict leaf analysis (zero non-no_return CALLs and
 * zero indirect tail calls).
 * When `callee_noescape` is non-NULL, allows:
 *   - direct CALLs when no tainted arg reg is passed to a potentially escaping param;
 *   - clean indirect CALLs when {RDI,RSI,RDX,RCX,R8,R9,RAX,R10} and target reg are untainted;
 *   - direct/indirect epilogue tail calls under the same non-escape rules.
 * Verified switch jump tables propagate taint into `jt_targets[]` when `!computed_jump &&
 * all_jt_bounds_verified && jt_target_count > 0`.
 * Tracks up to 64 distinct 8B-aligned spill slots in a single mutually exclusive base:
 *   - standard FP (`fp_candidate && !saw_and_align && frame_depth_ok && frame_bottom > 0`):
 *     `[rbp - d]` strictly inside `(callee_saved_bytes, frame_bottom]`;
 *   - AVX-aligned FP (`fp_candidate && saw_and_align && frame_depth_ok && frame_depth >= 8`):
 *     `[rsp + d]` strictly inside `[0, frame_depth)` (never touching alignment padding),
 *     rejecting any `[rbp - d]` memory read/write while a spill slot is tainted;
 *   - frameless (`!fp_candidate`):
 *     `[rsp + d]` strictly inside `[0, frame_depth - callee_saved_bytes)` when
 *     `frame_depth_ok && !saw_and_align`, or red-zone `[-128, -8]` when `is_leaf`.
 * `init_taint` seeds extra incoming tainted GPR bits at entry (0 when checking stack-pointer
 * privacy; (1u << arg_reg) when computing parameter non-escape summaries).
 * In ordinary mode returns 1 iff provably non-escaping. With seeds,
 * returns 1 on convergence, recording escapes instead of stopping early. */
static inline int tso_taint_non_escaping_core_sa(const TsoInsn *list, size_t count,
                                                 int fp_candidate, uint64_t callee_saved_bytes,
                                                 size_t pro_push_end, uint64_t fn_start,
                                                 uint64_t fn_end, const uint8_t *is_noret_call,
                                                 const uint8_t *in_tail_arr, uint16_t init_taint,
                                                 TsoCalleeNoEscapeFn callee_noescape,
                                                 TsoCalleeStackArgFn callee_stack_args,
                                                 void *callee_ctx,
                                                 int computed_jump, const uint64_t *jt_targets,
                                                 size_t jt_target_count, int all_jt_bounds_verified,
                                                 int frame_depth_ok, uint64_t frame_bottom,
                                                 uint64_t frame_depth, int saw_and_align, int is_leaf,
                                                 TsoBandSeeds *seeds, int *out_neg_ptr_arith) {
    if (out_neg_ptr_arith) *out_neg_ptr_arith = 0;
    if (!list || count == 0 || count > 16384) return 0;
    static const int arg_regs[6] = { RDI, RSI, RDX, RCX, R8, R9 };
    const uint16_t caller_saved_mask = (uint16_t)((1u << RAX) | (1u << RCX) | (1u << RDX) |
                                                  (1u << RSI) | (1u << RDI) | (1u << R8) |
                                                  (1u << R9) | (1u << R10) | (1u << R11));
    const uint16_t arg_and_rax_r10_mask = (uint16_t)((1u << RDI) | (1u << RSI) | (1u << RDX) |
                                                     (1u << RCX) | (1u << R8) | (1u << R9) |
                                                     (1u << RAX) | (1u << R10));
    const int seed_mode = seeds != NULL;
    const uint16_t base_taint = seed_mode ? 0 : (uint16_t)((1u << RSP) | (fp_candidate ? (1u << RBP) : 0));
    const int use_rbp_slots = fp_candidate && !saw_and_align && frame_depth_ok && frame_bottom > 0;
    const int rsp_spill_frame =
        (fp_candidate && saw_and_align && frame_depth_ok && frame_depth >= 8) ||
        (!fp_candidate && !saw_and_align && frame_depth_ok && frame_depth > callee_saved_bytes);
    const int rsp_spill_redzone = !fp_candidate && is_leaf;
    const int use_rsp_slots = rsp_spill_frame || rsp_spill_redzone;
    const int spill_ok = use_rbp_slots || use_rsp_slots;
    const uint64_t rsp_limit = fp_candidate
                                   ? frame_depth
                                   : (frame_depth > callee_saved_bytes ? frame_depth - callee_saved_bytes : 0);

    uint16_t stack_taint[512];
    uint64_t stack_slot_taint[512];
    uint8_t stack_reach[512];
    uint16_t *taint_in = stack_taint;
    uint64_t *slot_taint_in = stack_slot_taint;
    uint8_t *reachable = stack_reach;
    int heap_alloc = 0;
    if (count > 512) {
        taint_in = (uint16_t *)calloc(count, sizeof(uint16_t));
        slot_taint_in = (uint64_t *)calloc(count, sizeof(uint64_t));
        reachable = (uint8_t *)calloc(count, sizeof(uint8_t));
        if (!taint_in || !slot_taint_in || !reachable) {
            free(taint_in);
            free(slot_taint_in);
            free(reachable);
            return 0;
        }
        heap_alloc = 1;
    } else {
        memset(taint_in, 0, count * sizeof(uint16_t));
        memset(slot_taint_in, 0, count * sizeof(uint64_t));
        memset(reachable, 0, count * sizeof(uint8_t));
    }

    int64_t slot_offs[64];
    int slot_count = 0;
    int result = 0;

    reachable[0] = 1;
    taint_in[0] = (uint16_t)(init_taint & ~base_taint);

    for (int iter = 0; iter < 64; ++iter) {
        int changed = 0;
        for (size_t i = 0; i < count; ++i) {
            if (!reachable[i]) continue;
            const BbInsn *in = &list[i].in;
            const int m = in->mnemonic;
            const int is_pro_push = fp_candidate && i == 0;
            const int in_pro_push = i < pro_push_end;
            const int in_tail = in_tail_arr ? in_tail_arr[i] : 0;

            uint16_t t = taint_in[i];
            uint64_t st = slot_taint_in[i];
            const uint16_t T = (uint16_t)(t | base_taint);

            if (m == M(UD2) || m == M(HLT)) continue;
            if (tso_is_hard_dangerous_insn(in)) goto done;

            /* String ops (soft escape recovered via taint tracking). */
            int str_sz = 0;
            const int str_kind = tso_is_string_kind(in, &str_sz);
            if (str_kind) {
                if (str_kind == 1) { /* STOS* */
                    if (T & (1u << RAX)) goto done;
                    if (st != 0 && (T & (1u << RDI))) goto done;
                    if (in->rep) t &= (uint16_t)~(1u << RCX);
                } else if (str_kind == 2) { /* MOVS* */
                    if (st != 0 && ((T & (1u << RSI)) || (T & (1u << RDI)))) goto done;
                    if (in->rep) t &= (uint16_t)~(1u << RCX);
                } else if (str_kind == 3) { /* CMPS* / SCAS* */
                    /* REPE/REPNE can stop early leaving RCX derived from initial RCX: keep RCX taint. */
                } else if (str_kind == 4) { /* LODS* */
                    if (st != 0 && (T & (1u << RSI))) t |= (uint16_t)(1u << RAX);
                    else if (!in->rep && str_sz >= 4) t &= (uint16_t)~(1u << RAX);
                    if (in->rep) t &= (uint16_t)~(1u << RCX);
                }
                const uint64_t next = list[i].off + in->length;
                size_t nidx = i + 1;
                if (!(i + 1 < count && list[i + 1].off == next)) {
                    if (!tso_find_insn(list, count, next, &nidx)) goto done;
                }
                if (!reachable[nidx] || (taint_in[nidx] | t) != taint_in[nidx] ||
                    (slot_taint_in[nidx] | st) != slot_taint_in[nidx]) {
                    reachable[nidx] = 1;
                    taint_in[nidx] |= t;
                    slot_taint_in[nidx] |= st;
                    changed = 1;
                }
                continue;
            }

            if (m == M(CALL)) {
                if (is_noret_call && is_noret_call[i]) continue; /* never returns */
                if (in->count < 1 || (!callee_noescape && !seed_mode)) goto done;
                if (seed_mode && (!callee_noescape || st)) seeds->escape_all = 1;
                /* A tainted stack pointer in a private spill slot can leak indirectly through
                 * param_noescape callees (e.g. memcpy copying the slot contents) or 9+ stack args,
                 * so reject any returning CALL while any spill slot is tainted unless it is a
                 * direct call proven to read zero incoming stack-argument bytes. */
                if (st != 0 && !seed_mode) {
                    int can_keep_st = 0;
                    if (in->op[0].type == OP_IMM && callee_stack_args) {
                        const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                        if (callee_stack_args(tgt, callee_ctx) == 0) can_keep_st = 1;
                    }
                    if (!can_keep_st) goto done;
                }
                if (in->op[0].type != OP_IMM) {
                    /* Clean indirect call: no taint in arg regs, RAX, R10, or target reg/slot. */
                    if ((T & arg_and_rax_r10_mask) || tso_is_gpr_tainted(T, &in->op[0])) {
                        if (!seed_mode) goto done;
                        seeds->escape_all = 1;
                    }
                    if (st != 0 && in->op[0].type == OP_MEM) {
                        int64_t lo = 0, hi = 0;
                        if (tso_mem_slot_range(&in->op[0], use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi)) {
                            if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count)) goto done;
                        } else if ((in->op[0].base < 16 && ((T >> in->op[0].base) & 1u)) ||
                                   (in->op[0].index < 16 && ((T >> in->op[0].index) & 1u))) {
                            goto done;
                        }
                    }
                    t &= (uint16_t)~caller_saved_mask;
                } else {
                    const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                    const uint8_t ne = callee_noescape ? callee_noescape(tgt, callee_ctx) : 0;
                    for (int a = 0; a < 6; ++a) {
                        if ((T & (1u << arg_regs[a])) && !(ne & (1u << a))) {
                            if (!seed_mode) goto done;
                            seeds->escaped |= (uint16_t)(1u << arg_regs[a]);
                        }
                    }
                    const int rdi_was_tainted = (T & (1u << RDI)) != 0;
                    t &= (uint16_t)~caller_saved_mask;
                    if ((ne & TSO_CALLEE_RET_ARG0) && rdi_was_tainted) t |= (uint16_t)(1u << RAX);
                }
                if (seed_mode) seeds->derived |= t & caller_saved_mask;
                const uint64_t next = list[i].off + in->length;
                size_t nidx = i + 1;
                if (!(i + 1 < count && list[i + 1].off == next)) {
                    if (!tso_find_insn(list, count, next, &nidx)) goto done;
                }
                if (!reachable[nidx] || (taint_in[nidx] | t) != taint_in[nidx] ||
                    (slot_taint_in[nidx] | st) != slot_taint_in[nidx]) {
                    reachable[nidx] = 1;
                    taint_in[nidx] |= t;
                    slot_taint_in[nidx] |= st;
                    changed = 1;
                }
                continue;
            }
            if (m == M(JMP)) {
                if (in->count < 1) goto done;
                if (in->op[0].type != OP_IMM) {
                    if (in_tail) {
                        if (!callee_noescape) goto done;
                        if ((T & arg_and_rax_r10_mask) != 0) goto done;
                        int tgt_reg = -1, is_mem = 0;
                        if (!tso_indirect_tail_target(in, &tgt_reg, &is_mem)) goto done;
                        if (tgt_reg >= 0 && ((T >> tgt_reg) & 1u)) goto done;
                        if (T & ((1u << RAX) | (1u << RDX))) goto done;
                        continue;
                    }
                    if (!computed_jump && all_jt_bounds_verified && jt_target_count > 0 && jt_targets) {
                        for (size_t k = 0; k < jt_target_count; ++k) {
                            size_t tidx = 0;
                            if (!tso_find_insn(list, count, jt_targets[k], &tidx)) goto done;
                            if (!reachable[tidx] || (taint_in[tidx] | t) != taint_in[tidx] ||
                                (slot_taint_in[tidx] | st) != slot_taint_in[tidx]) {
                                reachable[tidx] = 1;
                                taint_in[tidx] |= t;
                                slot_taint_in[tidx] |= st;
                                changed = 1;
                            }
                        }
                        continue;
                    }
                    goto done;
                }
                const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                if (tgt < fn_start || tgt >= fn_end) {
                    if (!in_tail || !callee_noescape) goto done;
                    const uint8_t ne = callee_noescape(tgt, callee_ctx);
                    for (int a = 0; a < 6; ++a) {
                        if ((T & (1u << arg_regs[a])) && !(ne & (1u << a))) goto done;
                    }
                    if ((ne & TSO_CALLEE_RET_ARG0) && (T & (1u << RDI))) goto done;
                    if (T & ((1u << RAX) | (1u << RDX))) goto done;
                    continue;
                }
                size_t tidx = 0;
                if (!tso_find_insn(list, count, tgt, &tidx)) goto done;
                if (!reachable[tidx] || (taint_in[tidx] | t) != taint_in[tidx] ||
                    (slot_taint_in[tidx] | st) != slot_taint_in[tidx]) {
                    reachable[tidx] = 1;
                    taint_in[tidx] |= t;
                    slot_taint_in[tidx] |= st;
                    changed = 1;
                }
                continue;
            }
            if (m == M(RET)) {
                if (t & ((1u << RAX) | (1u << RDX))) {
                    if (!seed_mode) goto done;
                    seeds->escaped |= t & ((1u << RAX) | (1u << RDX));
                }
                continue;
            }

            /* Never mix RBP- and RSP-relative bases while a spill slot is tainted under stack alignment. */
            if (saw_and_align && st != 0) {
                for (int k = 0; k < in->count && k < 5; ++k) {
                    const BbOp *op = &in->op[k];
                    if (op->type == OP_MEM && (op->base == RBP || op->index == RBP))
                        goto done;
                }
            }
            /* RSP-relative spill offsets are invalid if RSP moves outside the verified epilogue tail while a slot is tainted. */
            if (use_rsp_slots && st != 0 && !in_tail) {
                if (m == M(PUSH) || m == M(POP) || m == M(LEAVE) ||
                    (in->count >= 1 && in->op[0].type == OP_REG &&
                     in->op[0].kind == RK_GPR && in->op[0].reg == RSP &&
                     m != M(CMP) && m != M(TEST) && m != M(BT))) {
                    goto done;
                }
            }

            /* Check whether any source memory operand overlaps a tainted private spill slot. */
            int mem_read_tainted = 0;
            if (st != 0) {
                const int src_start = (m == M(CMP) || m == M(TEST) || m == M(BT) ||
                                       m == M(XCHG) || m == M(CMPXCHG) || m == M(XADD) ||
                                       m == M(CMPXCHG8B) || m == M(CMPXCHG16B) ||
                                       m == M(PUSH) || m == M(MUL) || m == M(DIV) ||
                                       m == M(IDIV) || (m == M(IMUL) && in->count == 1)) ? 0 : 1;
                for (int k = src_start; k < in->count && k < 5; ++k) {
                    const BbOp *op = &in->op[k];
                    if (op->type != OP_MEM) continue;
                    int64_t lo = 0, hi = 0;
                    if (tso_mem_slot_range(op, use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi)) {
                        if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count))
                            mem_read_tainted = 1;
                    } else if ((op->base < 16 && ((T >> op->base) & 1u)) ||
                               (op->index < 16 && ((T >> op->index) & 1u))) {
                        mem_read_tainted = 1;
                    }
                }
            }

            /* Reject storing any tainted value to memory (except tracked 8B spill slots)
             * or moving a tainted value into a vector register. */
            if (m == M(PUSH)) {
                if (mem_read_tainted) goto done;
                if (in->count >= 1 && !is_pro_push && tso_is_gpr_tainted(T, &in->op[0])) {
                    if (!(in_pro_push && in->op[0].reg == RBP && fp_candidate)) goto done;
                }
            } else if (m == M(XCHG) && in->count >= 2) {
                if (in->op[0].type == OP_MEM) {
                    if (tso_is_gpr_tainted(T, &in->op[1])) goto done;
                    if (st != 0) {
                        int64_t lo = 0, hi = 0;
                        if (tso_mem_slot_range(&in->op[0], use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi)) {
                            if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count)) goto done;
                        } else if ((in->op[0].base < 16 && ((T >> in->op[0].base) & 1u)) ||
                                   (in->op[0].index < 16 && ((T >> in->op[0].index) & 1u))) goto done;
                    }
                }
                if (in->op[1].type == OP_MEM) {
                    if (tso_is_gpr_tainted(T, &in->op[0])) goto done;
                    if (st != 0) {
                        int64_t lo = 0, hi = 0;
                        if (tso_mem_slot_range(&in->op[1], use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi)) {
                            if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count)) goto done;
                        } else if ((in->op[1].base < 16 && ((T >> in->op[1].base) & 1u)) ||
                                   (in->op[1].index < 16 && ((T >> in->op[1].index) & 1u))) goto done;
                    }
                }
            } else if (m == M(CMPXCHG) && in->count >= 2) {
                if (in->op[0].type == OP_MEM) {
                    if ((T & (1u << RAX)) || tso_is_gpr_tainted(T, &in->op[1])) goto done;
                    if (st != 0) {
                        int64_t lo = 0, hi = 0;
                        if (tso_mem_slot_range(&in->op[0], use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi)) {
                            if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count)) goto done;
                        } else if ((in->op[0].base < 16 && ((T >> in->op[0].base) & 1u)) ||
                                   (in->op[0].index < 16 && ((T >> in->op[0].index) & 1u))) goto done;
                    }
                }
            } else if (m == M(CMPXCHG8B) || m == M(CMPXCHG16B)) {
                if ((T & ((1u << RAX) | (1u << RBX) | (1u << RCX) | (1u << RDX))) != 0) goto done;
                if (st != 0 && in->count >= 1 && in->op[0].type == OP_MEM) {
                    int64_t lo = 0, hi = 0;
                    if (tso_mem_slot_range(&in->op[0], use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi)) {
                        if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count)) goto done;
                    } else if ((in->op[0].base < 16 && ((T >> in->op[0].base) & 1u)) ||
                               (in->op[0].index < 16 && ((T >> in->op[0].index) & 1u))) goto done;
                }
            } else if (m == M(XADD) && in->count >= 2) {
                if (in->op[0].type == OP_MEM) {
                    if (tso_is_gpr_tainted(T, &in->op[1])) goto done;
                    if (st != 0) {
                        int64_t lo = 0, hi = 0;
                        if (tso_mem_slot_range(&in->op[0], use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi)) {
                            if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count)) goto done;
                        } else if ((in->op[0].base < 16 && ((T >> in->op[0].base) & 1u)) ||
                                   (in->op[0].index < 16 && ((T >> in->op[0].index) & 1u))) goto done;
                    }
                }
            } else if (m == M(CMP) || m == M(TEST) || m == M(BT)) {
                /* read-only comparison: never stores to memory */
            } else if (in->count >= 2 && in->op[0].type == OP_MEM) {
                const BbOp *dst = &in->op[0];
                int val_tainted = 0;
                for (int k = 1; k < in->count && k < 5; ++k)
                    if (tso_is_gpr_tainted(T, &in->op[k])) val_tainted = 1;
                int is_exact_spill_slot = 0;
                int64_t exact_slot_off = 0;
                if (spill_ok && !in_tail && m == M(MOV) && dst->size == 8 &&
                    !dst->segment && dst->index == 0xff && (dst->disp & 7) == 0) {
                    if (use_rbp_slots && dst->base == RBP && dst->disp < 0 &&
                        (uint64_t)(-dst->disp) > callee_saved_bytes &&
                        (uint64_t)(-dst->disp) <= frame_bottom) {
                        is_exact_spill_slot = 1;
                        exact_slot_off = dst->disp;
                    } else if (use_rsp_slots && !in_pro_push && dst->base == RSP) {
                        const int64_t d = dst->disp;
                        if ((rsp_spill_frame && d >= 0 && (uint64_t)d < rsp_limit &&
                             (uint64_t)d + 8 <= rsp_limit) ||
                            (rsp_spill_redzone && d >= -128 && d < 0 && d + 8 <= 0)) {
                            is_exact_spill_slot = 1;
                            exact_slot_off = d;
                        }
                    }
                }
                if (is_exact_spill_slot) {
                    if (val_tainted) {
                        const int sidx = tso_slot_find_or_add(slot_offs, &slot_count, exact_slot_off);
                        if (sidx < 0) goto done;
                        st |= (UINT64_C(1) << sidx);
                    } else if (st != 0) {
                        const int sidx = tso_slot_find(slot_offs, slot_count, exact_slot_off);
                        if (sidx >= 0) st &= ~(UINT64_C(1) << sidx);
                    }
                } else {
                    if (val_tainted) {
                        if (!seed_mode) goto done;
                        seeds->escape_all = 1;
                    }
                    if (st != 0 && (dst->base == RSP || (use_rsp_slots && fp_candidate && dst->base == RBP))) {
                        int64_t lo = 0, hi = 0;
                        if (!tso_mem_slot_range(dst, use_rbp_slots, use_rsp_slots, frame_bottom, &lo, &hi))
                            goto done;
                        if (tso_range_overlaps_tainted_slot(lo, hi, st, slot_offs, slot_count))
                            goto done;
                    }
                }
            } else if (in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_VEC) {
                /* Moving a tainted GPR or reading a tainted spill slot into a vector reg escapes. */
                if (mem_read_tainted) goto done;
                for (int k = 1; k < in->count && k < 5; ++k)
                    if (tso_is_gpr_tainted(T, &in->op[k])) goto done;
            }

            /* Partial writes can change the low bits of an existing pointer
             * even when every explicit source is clean. */
            if (seed_mode && out_neg_ptr_arith && in->count && in->op[0].size < 4 &&
                tso_is_gpr_tainted(T, &in->op[0]) && m != M(CMP) && m != M(TEST) &&
                m != M(BT) && m != M(NOP))
                *out_neg_ptr_arith = 1;

            /* Propagate taint through GPR destinations (skipping RSP and FP-mode RBP). */
            if (m == M(POP) && in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_GPR) {
                const int r = in->op[0].reg;
                if (r < 16 && r != RSP && !(fp_candidate && r == RBP)) t &= (uint16_t)~(1u << r);
            } else if (m == M(LEAVE)) {
                /* restores caller RBP; base_taint stays outside t */
            } else if (m == M(RDTSC) || m == M(RDTSCP)) {
                t &= (uint16_t)~((1u << RAX) | (1u << RDX));
                if (m == M(RDTSCP)) t &= (uint16_t)~(1u << RCX);
            } else if (m == M(CDQ) || m == M(CQO)) {
                if (t & (1u << RAX)) t |= (uint16_t)(1u << RDX);
                else t &= (uint16_t)~(1u << RDX);
            } else if (m == M(CWD)) {
                if (t & (1u << RAX)) t |= (uint16_t)(1u << RDX);
            } else if (m == M(XCHG) && in->count >= 2 &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
                       in->op[1].type == OP_REG && in->op[1].kind == RK_GPR &&
                       in->op[0].reg < 16 && in->op[1].reg < 16) {
                const int r0 = in->op[0].reg, r1 = in->op[1].reg;
                const uint16_t b0 = (uint16_t)((T >> r0) & 1u);
                const uint16_t b1 = (uint16_t)((T >> r1) & 1u);
                if (in->op[0].size >= 4) {
                    if (r0 != RSP && !(fp_candidate && r0 == RBP)) {
                        t = (uint16_t)((t & ~(1u << r0)) | (b1 << r0));
                    }
                    if (r1 != RSP && !(fp_candidate && r1 == RBP)) {
                        t = (uint16_t)((t & ~(1u << r1)) | (b0 << r1));
                    }
                } else if (b0 || b1) {
                    /* 8/16-bit XCHG preserves upper bits: taint both, never clear. */
                    if (r0 != RSP && !(fp_candidate && r0 == RBP)) t |= (uint16_t)(1u << r0);
                    if (r1 != RSP && !(fp_candidate && r1 == RBP)) t |= (uint16_t)(1u << r1);
                }
            } else if (m == M(XADD) && in->count >= 2 &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
                       in->op[1].type == OP_REG && in->op[1].kind == RK_GPR &&
                       in->op[0].reg < 16 && in->op[1].reg < 16) {
                const int r0 = in->op[0].reg, r1 = in->op[1].reg;
                const uint16_t b0 = (uint16_t)((T >> r0) & 1u);
                const uint16_t b1 = (uint16_t)((T >> r1) & 1u);
                if (b0 || b1) {
                    if (r0 != RSP && !(fp_candidate && r0 == RBP)) t |= (uint16_t)(1u << r0);
                    if (r1 != RSP && !(fp_candidate && r1 == RBP)) t |= (uint16_t)(1u << r1);
                } else if (in->op[0].size >= 4) {
                    if (r0 != RSP && !(fp_candidate && r0 == RBP)) t &= (uint16_t)~(1u << r0);
                    if (r1 != RSP && !(fp_candidate && r1 == RBP)) t &= (uint16_t)~(1u << r1);
                }
            } else if (m == M(CMPXCHG) && in->count >= 2 &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
                       in->op[1].type == OP_REG && in->op[1].kind == RK_GPR &&
                       in->op[0].reg < 16 && in->op[1].reg < 16) {
                const int r0 = in->op[0].reg, r1 = in->op[1].reg;
                if (((T >> r0) & 1u) && !(fp_candidate && RAX == RBP)) {
                    t |= (uint16_t)(1u << RAX);
                }
                if (((T >> r1) & 1u) && r0 != RSP && !(fp_candidate && r0 == RBP)) {
                    t |= (uint16_t)(1u << r0);
                }
            } else if (m == M(LEA) && in->count >= 2 &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_GPR && in->op[0].reg < 16) {
                const int dreg = in->op[0].reg;
                if (dreg != RSP && !(fp_candidate && dreg == RBP)) {
                    const BbOp *src = &in->op[1];
                    int src_t = 0;
                    if (seed_mode && src->type == OP_AGEN &&
                        (src->base == RSP || (fp_candidate && src->base == RBP))) {
                        src_t = 1;
                    } else if (src->type == OP_AGEN) {
                        if (src->base < 16 && ((T >> src->base) & 1u)) src_t = 1;
                        if (src->index < 16 && ((T >> src->index) & 1u)) src_t = 1;
                        /* A derived base needs the same index proof as a direct stack LEA.
                         * A partial destination also preserves the old upper address bits. */
                        if (seed_mode && src_t && out_neg_ptr_arith &&
                            (in->op[0].size < 4 || (in->op[0].size != 4 && src->disp < 0) ||
                             (src->index != 0xff &&
                              !tso_index_zero_extended(list, i, src->index, seeds->targets,
                                                       seeds->target_count, jt_targets, jt_target_count))))
                            *out_neg_ptr_arith = 1;
                    }
                    if (src_t) t |= (uint16_t)(1u << dreg);
                    else t &= (uint16_t)~(1u << dreg);
                } else if (dreg == RSP && in_tail && fp_candidate &&
                           tso_is_lea_rsp_rbp_cs(in, callee_saved_bytes)) {
                    /* allowed epilogue restore */
                }
            } else if ((m == M(MOV) || m == M(MOVZX) || m == M(MOVSX) || m == M(MOVSXD) ||
                        m == M(MOVBE)) && in->count >= 2 &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_GPR && in->op[0].reg < 16) {
                const int dreg = in->op[0].reg;
                if (dreg != RSP && !(fp_candidate && dreg == RBP)) {
                    if (mem_read_tainted || tso_is_gpr_tainted(T, &in->op[1])) t |= (uint16_t)(1u << dreg);
                    else if (in->op[0].size >= 4) t &= (uint16_t)~(1u << dreg);
                }
            } else if ((m == M(XOR) || m == M(SUB)) && in->count >= 2 &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
                       in->op[1].type == OP_REG && in->op[1].kind == RK_GPR &&
                       in->op[0].reg == in->op[1].reg && in->op[0].size >= 4 && in->op[0].reg < 16) {
                const int dreg = in->op[0].reg;
                if (dreg != RSP && !(fp_candidate && dreg == RBP)) t &= (uint16_t)~(1u << dreg);
            } else if (m == M(MULX) && in->count >= 2 &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
                       in->op[1].type == OP_REG && in->op[1].kind == RK_GPR &&
                       in->op[0].reg < 16 && in->op[1].reg < 16) {
                const int r0 = in->op[0].reg, r1 = in->op[1].reg;
                const int src_t = mem_read_tainted || ((T & (1u << RDX)) != 0) ||
                                  (in->count >= 3 && tso_is_gpr_tainted(T, &in->op[2]));
                if (src_t) {
                    if (r0 != RSP && !(fp_candidate && r0 == RBP)) t |= (uint16_t)(1u << r0);
                    if (r1 != RSP && !(fp_candidate && r1 == RBP)) t |= (uint16_t)(1u << r1);
                } else if (in->op[0].size >= 4) {
                    if (r0 != RSP && !(fp_candidate && r0 == RBP)) t &= (uint16_t)~(1u << r0);
                    if (r1 != RSP && !(fp_candidate && r1 == RBP)) t &= (uint16_t)~(1u << r1);
                }
            } else if (m == M(MUL) || (m == M(IMUL) && in->count == 1)) {
                int any_t = mem_read_tainted || ((t & (1u << RAX)) != 0);
                if (in->count >= 1 && tso_is_gpr_tainted(T, &in->op[0])) any_t = 1;
                if (any_t) t |= (uint16_t)((1u << RAX) | (1u << RDX));
                else if (in->op[0].size >= 4) t &= (uint16_t)~((1u << RAX) | (1u << RDX));
            } else if (m == M(DIV) || m == M(IDIV)) {
                int any_t = mem_read_tainted || ((t & ((1u << RAX) | (1u << RDX))) != 0);
                if (in->count >= 1 && tso_is_gpr_tainted(T, &in->op[0])) any_t = 1;
                if (any_t) t |= (uint16_t)((1u << RAX) | (1u << RDX));
                else if (in->op[0].size >= 4) t &= (uint16_t)~((1u << RAX) | (1u << RDX));
            } else if (m == M(CMP) || m == M(TEST) || m == M(BT) || m == M(NOP) ||
                       m == M(ENDBR64) || m == M(PAUSE) || m == M(CLD) || m == M(STD) ||
                       m == M(LFENCE) || m == M(SFENCE) || m == M(MFENCE)) {
                /* read-only on GPRs */
            } else if (in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
                       in->op[0].reg < 16) {
                const int dreg = in->op[0].reg;
                if (dreg != RSP && !(fp_candidate && dreg == RBP)) {
                    int src_t = mem_read_tainted;
                    int is_cmov = tso_is_cmov(m);
                    int is_partial = (in->op[0].size < 4) || is_cmov || m == M(BSF) || m == M(BSR) ||
                                     m == M(ADC) || m == M(SBB) || m == M(BSWAP) || m == M(CBW) ||
                                     m == M(CWDE) || m == M(CDQE);
                    int start_k = (m == M(TZCNT) || m == M(LZCNT) || m == M(POPCNT) ||
                                   m == M(BSF) || m == M(BSR) || m == M(ANDN) || m == M(BEXTR) ||
                                   m == M(BLSR) || m == M(BLSI) || m == M(BLSMSK) ||
                                   (m == M(IMUL) && in->count == 3) || is_cmov) ? 1 : 0;
                    for (int k = start_k; k < in->count && k < 5; ++k)
                        if (tso_is_gpr_tainted(T, &in->op[k])) src_t = 1;
                    if (seed_mode && out_neg_ptr_arith && src_t) {
                        /* Only unconditional dword writes discard the upper bits.
                         * Keep taint so later reconstruction is checked too. */
                        const int zero_ext = in->op[0].size == 4 &&
                            (m == M(SUB) || m == M(AND) || m == M(NEG) || m == M(DEC) ||
                             m == M(ADD) || m == M(INC) || m == M(OR) || m == M(XOR));
                        const int nonnegative = in->op[0].size == 8 &&
                            (m == M(INC) || (m == M(ADD) && in->count >= 2 &&
                             in->op[1].type == OP_IMM && in->op[1].disp >= 0));
                        if (!zero_ext && !nonnegative && !(is_cmov && in->op[0].size == 8))
                            *out_neg_ptr_arith = 1;
                    }
                    if (src_t) t |= (uint16_t)(1u << dreg);
                    else if (!is_partial) t &= (uint16_t)~(1u << dreg);
                }
            }

            /* Only a direct stack LEA can introduce a known bound. For
             * other writes include implicit and secondary destinations too. */
            if (seed_mode && !(m == M(LEA) && in->count >= 2 && in->op[1].type == OP_AGEN &&
                               (in->op[1].base == RSP || (fp_candidate && in->op[1].base == RBP)))) {
                if (m == M(MOV) || m == M(MOVZX) || m == M(LEA)) {
                    if (in->count && in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
                        in->op[0].reg < 16)
                        seeds->derived |= t & (1u << in->op[0].reg);
                } else {
                    seeds->derived |= t;
                }
            }

            /* Propagate to branch target (if conditional) and fall-through. */
            if (tso_is_cond_branch(m)) {
                if (in->count < 1 || in->op[0].type != OP_IMM) goto done;
                const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                if (tgt < fn_start || tgt >= fn_end) goto done;
                size_t tidx = 0;
                if (!tso_find_insn(list, count, tgt, &tidx)) goto done;
                if (!reachable[tidx] || (taint_in[tidx] | t) != taint_in[tidx] ||
                    (slot_taint_in[tidx] | st) != slot_taint_in[tidx]) {
                    reachable[tidx] = 1;
                    taint_in[tidx] |= t;
                    slot_taint_in[tidx] |= st;
                    changed = 1;
                }
            }
            if (m != M(INVALID)) {
                const uint64_t next = list[i].off + in->length;
                size_t nidx = i + 1;
                if (!(i + 1 < count && list[i + 1].off == next)) {
                    if (!tso_find_insn(list, count, next, &nidx)) goto done;
                }
                if (!reachable[nidx] || (taint_in[nidx] | t) != taint_in[nidx] ||
                    (slot_taint_in[nidx] | st) != slot_taint_in[nidx]) {
                    reachable[nidx] = 1;
                    taint_in[nidx] |= t;
                    slot_taint_in[nidx] |= st;
                    changed = 1;
                }
            }
        }
        if (!changed) { result = 1; break; }
    }
done:
    if (heap_alloc) {
        free(taint_in);
        free(slot_taint_in);
        free(reachable);
    }
    return result;
}

static inline int tso_taint_non_escaping_core(const TsoInsn *list, size_t count,
                                              int fp_candidate, uint64_t callee_saved_bytes,
                                              size_t pro_push_end, uint64_t fn_start,
                                              uint64_t fn_end, const uint8_t *is_noret_call,
                                              const uint8_t *in_tail_arr, uint16_t init_taint,
                                              TsoCalleeNoEscapeFn callee_noescape, void *callee_ctx,
                                              int computed_jump, const uint64_t *jt_targets,
                                              size_t jt_target_count, int all_jt_bounds_verified,
                                              int frame_depth_ok, uint64_t frame_bottom,
                                              uint64_t frame_depth, int saw_and_align, int is_leaf,
                                              TsoBandSeeds *seeds, int *out_neg_ptr_arith) {
    return tso_taint_non_escaping_core_sa(list, count, fp_candidate, callee_saved_bytes,
                                          pro_push_end, fn_start, fn_end, is_noret_call,
                                          in_tail_arr, init_taint, callee_noescape, NULL,
                                          callee_ctx, computed_jump, jt_targets, jt_target_count,
                                          all_jt_bounds_verified, frame_depth_ok, frame_bottom,
                                          frame_depth, saw_and_align, is_leaf, seeds,
                                          out_neg_ptr_arith);
}

static inline int tso_taint_non_escaping_sa(const TsoInsn *list, size_t count,
                                            int fp_candidate, uint64_t callee_saved_bytes,
                                            size_t pro_push_end, uint64_t fn_start,
                                            uint64_t fn_end, const uint8_t *is_noret_call,
                                            const uint8_t *in_tail_arr, uint16_t init_taint,
                                            TsoCalleeNoEscapeFn callee_noescape,
                                            TsoCalleeStackArgFn callee_stack_args,
                                            void *callee_ctx,
                                            int computed_jump, const uint64_t *jt_targets,
                                            size_t jt_target_count, int all_jt_bounds_verified,
                                            int frame_depth_ok, uint64_t frame_bottom,
                                            uint64_t frame_depth, int saw_and_align, int is_leaf) {
    return tso_taint_non_escaping_core_sa(list, count, fp_candidate, callee_saved_bytes, pro_push_end,
                                          fn_start, fn_end, is_noret_call, in_tail_arr, init_taint,
                                          callee_noescape, callee_stack_args, callee_ctx,
                                          computed_jump, jt_targets, jt_target_count,
                                          all_jt_bounds_verified, frame_depth_ok, frame_bottom,
                                          frame_depth, saw_and_align, is_leaf, NULL, NULL);
}

static inline int tso_taint_non_escaping_ex(const TsoInsn *list, size_t count,
                                            int fp_candidate, uint64_t callee_saved_bytes,
                                            size_t pro_push_end, uint64_t fn_start,
                                            uint64_t fn_end, const uint8_t *is_noret_call,
                                            const uint8_t *in_tail_arr, uint16_t init_taint,
                                            TsoCalleeNoEscapeFn callee_noescape, void *callee_ctx,
                                            int computed_jump, const uint64_t *jt_targets,
                                            size_t jt_target_count, int all_jt_bounds_verified,
                                            int frame_depth_ok, uint64_t frame_bottom,
                                            uint64_t frame_depth, int saw_and_align, int is_leaf) {
    return tso_taint_non_escaping_sa(list, count, fp_candidate, callee_saved_bytes, pro_push_end,
                                     fn_start, fn_end, is_noret_call, in_tail_arr, init_taint,
                                     callee_noescape, NULL, callee_ctx, computed_jump, jt_targets,
                                     jt_target_count, all_jt_bounds_verified, frame_depth_ok,
                                     frame_bottom, frame_depth, saw_and_align, is_leaf);
}

static inline int tso_taint_non_escaping(const TsoInsn *list, size_t count,
                                         int fp_candidate, uint64_t callee_saved_bytes,
                                         size_t pro_push_end, uint64_t fn_start,
                                         uint64_t fn_end, const uint8_t *is_noret_call,
                                         const uint8_t *in_tail_arr, uint16_t init_taint,
                                         TsoCalleeNoEscapeFn callee_noescape, void *callee_ctx,
                                         int computed_jump, const uint64_t *jt_targets,
                                         size_t jt_target_count, int all_jt_bounds_verified,
                                         int frame_depth_ok, uint64_t frame_bottom) {
    return tso_taint_non_escaping_ex(list, count, fp_candidate, callee_saved_bytes, pro_push_end,
                                     fn_start, fn_end, is_noret_call, in_tail_arr, init_taint,
                                     callee_noescape, callee_ctx, computed_jump, jt_targets,
                                     jt_target_count, all_jt_bounds_verified, frame_depth_ok,
                                     frame_bottom, 0, 0, 0);
}

static inline int tso_leaf_taint_non_escaping(const TsoInsn *list, size_t count,
                                              int fp_candidate, uint64_t callee_saved_bytes,
                                              size_t pro_push_end, uint64_t fn_start,
                                              uint64_t fn_end, const uint8_t *is_noret_call,
                                              const uint8_t *in_tail_arr) {
    return tso_taint_non_escaping_ex(list, count, fp_candidate, callee_saved_bytes, pro_push_end,
                                     fn_start, fn_end, is_noret_call, in_tail_arr, 0, NULL, NULL,
                                     0, NULL, 0, 0, 0, 0, 0, 0, 0);
}

/* Checks a single instruction for stack-pointer escapes, invalidating RSP/RBP privacy rules.
 * Sets *out_cs_ok = 0 if the instruction breaks callee_save_private (allows OP_AGEN [rbp + disp]
 * strictly below the callee-saved push area: disp < -(int64_t)callee_saved_bytes && disp >= -0x1000000,
 * and for AVX-aligned FP frames allows OP_AGEN [rsp + disp] with 0 <= disp < pro_depth).
 * Returns: 1 = clean, 2 = soft stack-address escape (recoverable by leaf taint analysis),
 *          0 = hard escape (never stack_private). */
static inline int tso_check_insn_escape_ex(const BbInsn *in, int is_prologue_push_rbp,
                                           int is_prologue_mov_rbp_rsp, int fp_candidate,
                                           int in_epilogue_tail, int is_patch,
                                           int in_pro_push, int in_body_after_pro,
                                           int saw_and_align, uint64_t pro_depth,
                                           uint64_t callee_saved_bytes,
                                           int *out_modifies_rsp, int *out_cs_ok,
                                           int *out_cs_used_rsp_agen) {
    const int m = in->mnemonic;
    if (tso_is_hard_dangerous_insn(in)) { *out_cs_ok = 0; return 0; }
    if (tso_is_string_insn(in)) { *out_cs_ok = 0; return 2; }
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
    int status = 1;
    for (int k = 0; k < in->count && k < 5; ++k) {
        const BbOp *op = &in->op[k];
        if (op->type == OP_AGEN) {
            if (op->segment && (op->base == RSP || op->index == RSP ||
                                (fp_candidate && (op->base == RBP || op->index == RBP)))) {
                *out_cs_ok = 0;
                return 0;
            }
            if (op->base == RSP || op->index == RSP) {
                status = 2;
                if (fp_candidate && saw_and_align && !is_patch && in_body_after_pro &&
                    !in_epilogue_tail && pro_depth > 0 && op->base == RSP && op->index == 0xff &&
                    op->disp >= 0 && (uint64_t)op->disp < pro_depth) {
                    if (out_cs_used_rsp_agen) *out_cs_used_rsp_agen = 1;
                } else {
                    *out_cs_ok = 0;
                }
                continue;
            }
            if (fp_candidate && (op->base == RBP || op->index == RBP)) {
                status = 2;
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
            /* Reading RSP in MOV/LEA-like src is a soft escape; writing RSP or PUSH rsp is hard. */
            if (m == M(MOV) && k == 1 && op->size == 8 && !is_patch) { status = 2; continue; }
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
            if (m == M(MOV) && k == 1 && op->size == 8 && !is_patch) { status = 2; continue; }
            return 0;
        }
    }
    if (m == M(LEAVE) && (!fp_candidate || is_patch || !in_epilogue_tail)) {
        *out_cs_ok = 0;
        return 0;
    }
    return status;
}

static inline int tso_check_insn_escape(const BbInsn *in, int is_prologue_push_rbp,
                                        int is_prologue_mov_rbp_rsp, int fp_candidate,
                                        int in_epilogue_tail, int is_patch,
                                        int in_pro_push, uint64_t callee_saved_bytes,
                                        int *out_modifies_rsp, int *out_cs_ok) {
    return tso_check_insn_escape_ex(in, is_prologue_push_rbp, is_prologue_mov_rbp_rsp,
                                    fp_candidate, in_epilogue_tail, is_patch, in_pro_push,
                                    0, 0, 0, callee_saved_bytes, out_modifies_rsp, out_cs_ok,
                                    NULL) == 1;
}

/* True iff epilogue tail at list[start..jmp_idx] restores rsp back to entry_rsp before an
 * out-of-function JMP tail-call (conservative). */
static inline int tso_tail_restores_rsp(const TsoInsn *list, size_t count, size_t start,
                                        size_t jmp_idx, int fp_candidate, int saw_and_align,
                                        uint64_t pro_depth, uint64_t callee_saved_bytes) {
    if (pro_depth == 0 && !saw_and_align && callee_saved_bytes == 0 && !fp_candidate) return 1;
    (void)count;
    int restored_fp = 0;
    uint64_t add_sum = 0;
    uint64_t pop_bytes = 0;
    int saw_mov_or_lea = 0;
    for (size_t k = start; k < jmp_idx; ++k) {
        const BbInsn *in = &list[k].in;
        const int m = in->mnemonic;
        if (m == M(LEAVE)) { restored_fp = 1; saw_mov_or_lea = 1; }
        else if (fp_candidate && m == M(MOV) && in->count >= 2 &&
                 tso_is_reg(&in->op[0], RSP) && tso_is_reg(&in->op[1], RBP)) {
            saw_mov_or_lea = 1;
            pop_bytes = 0;
        } else if (fp_candidate && tso_is_lea_rsp_rbp_cs(in, callee_saved_bytes)) {
            saw_mov_or_lea = 1;
            pop_bytes = 0;
        } else if (m == M(ADD) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
                   in->op[1].type == OP_IMM && in->op[1].disp >= 0) {
            add_sum += (uint64_t)in->op[1].disp;
        } else if (m == M(POP) && in->count >= 1 && tso_is_gpr64(&in->op[0])) {
            pop_bytes += 8;
            if (fp_candidate && in->op[0].reg == RBP) restored_fp = 1;
        }
    }
    if (fp_candidate) return restored_fp && (saw_mov_or_lea || add_sum + pop_bytes == pro_depth);
    return !saw_and_align && add_sum + pop_bytes == pro_depth;
}

static inline int tso_is_readonly_mem_insn(int m) {
    return m == M(CMP) || m == M(TEST) || m == M(BT) || m == M(COMISS) || m == M(UCOMISS) ||
           m == M(COMISD) || m == M(UCOMISD) || m == M(VCOMISS) || m == M(VUCOMISS) ||
           m == M(VCOMISD) || m == M(VUCOMISD) || m == M(PTEST) || m == M(VPTEST) ||
           m == M(VTESTPS) || m == M(VTESTPD) || m == M(LEA);
}

/* Walk backwards from all returning calls together. Each instruction enters
 * the dynamic worklist once, even when several calls share its setup. One
 * synthetic node connects verified indirect jumps to their targets. */
typedef struct {
    size_t head, next[2], work;
    int jt_entry;
    uint32_t seen;
    int64_t hi;
} TsoArgNode;

static inline void tso_arg_edge(TsoArgNode *nodes, size_t from, size_t to, size_t edge) {
    nodes[from].next[edge] = nodes[to].head;
    nodes[to].head = 2 * from + edge + 1;
}

static inline int64_t tso_arg_walk(TsoArgNode *nodes, size_t count, size_t init_n, uint32_t gen) {
    int64_t hi = 0;
    size_t n = init_n;
    for (size_t j = 0; j < n; ++j) {
        const size_t i = nodes[j].work;
        /* Earlier calls can leave arguments in place, so gaps prove nothing. */
        if (nodes[i].hi > hi) hi = nodes[i].hi;
        if (nodes[i].jt_entry && nodes[count].seen != gen) {
            nodes[count].seen = gen;
            nodes[n++].work = count;
        }
        for (size_t id = nodes[i].head; id; ) {
            const size_t pred = (id - 1) / 2;
            id = nodes[pred].next[(id - 1) % 2];
            if (nodes[pred].seen == gen) continue;
            nodes[pred].seen = gen;
            nodes[n++].work = pred;
        }
    }
    return hi;
}

static inline int64_t tso_outgoing_prefix_sa(const TsoInsn *list, size_t count,
                                             const uint8_t *is_noret_call, const uint8_t *tail,
                                             const uint64_t *jt_targets, size_t jt_count,
                                             TsoCalleeStackArgFn callee_stack_args,
                                             void *callee_ctx) {
    if (count >= SIZE_MAX / sizeof(TsoArgNode) || (jt_count && !jt_targets)) return -1;
    TsoArgNode *nodes = calloc(count + 1, sizeof(*nodes));
    int64_t hi = -1;
    if (!nodes) return -1;
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        const int m = in->mnemonic;
        if (m == M(CALL) || m == M(RET) || m == M(UD2) || m == M(HLT)) continue;
        size_t to;
        if (m == M(JMP) || tso_is_cond_branch(m)) {
            if (in->count && in->op[0].type == OP_IMM) {
                if (tso_find_insn(list, count, list[i].off + (uint64_t)in->op[0].disp, &to))
                    tso_arg_edge(nodes, i, to, 0);
            } else if (!(tail && tail[i])) {
                if (!jt_count) goto done;
                tso_arg_edge(nodes, i, count, 0);
            }
            if (m == M(JMP)) continue;
        }
        const uint64_t next = list[i].off + in->length;
        if (i + 1 < count && list[i + 1].off == next) tso_arg_edge(nodes, i, i + 1, 1);
        else if (tso_find_insn(list, count, next, &to)) tso_arg_edge(nodes, i, to, 1);

        if ((tail && tail[i]) || tso_is_readonly_mem_insn(m)) continue;
        for (int k = 0; k < in->count && k < 5; ++k) {
            const BbOp *op = &in->op[k];
            if (!tso_is_mem_base_or_index(op, RSP)) continue;
            if (k && m != M(XCHG) && m != M(XADD) && m != M(CMPXCHG)) continue;
            if (op->segment || op->index != 0xff || !op->size || op->disp > INT32_MAX) goto done;
            if (op->disp < 0) continue;
            if (nodes[i].hi) goto done; /* ambiguous multiple destinations */
            nodes[i].hi = op->disp + op->size;
        }
    }
    for (size_t j = 0; j < jt_count; ++j) {
        size_t target;
        if (!tso_find_insn(list, count, jt_targets[j], &target)) goto done;
        nodes[target].jt_entry = 1;
    }
    hi = 0;
    uint32_t gen = 1;
    size_t unb_n = 0;
    size_t finite_walks = 0;
    size_t rem_n = 0;
    uint32_t rem_cap = 0;
    for (size_t call = 0; call < count; ++call) {
        const BbInsn *in = &list[call].in;
        if (in->mnemonic != M(CALL) || (is_noret_call && is_noret_call[call])) continue;
        uint32_t k = UINT32_MAX;
        if (callee_stack_args && in->count >= 1 && in->op[0].type == OP_IMM) {
            const uint64_t tgt = list[call].off + (uint64_t)in->op[0].disp;
            k = callee_stack_args(tgt, callee_ctx);
        }
        if (k == 0) continue;
        if (k == UINT32_MAX) {
            nodes[call].seen = gen;
            nodes[unb_n++].work = call;
        }
    }
    if (unb_n) {
        const int64_t w = tso_arg_walk(nodes, count, unb_n, gen);
        if (w > hi) hi = w;
    }
    if (callee_stack_args) {
        for (size_t call = 0; call < count; ++call) {
            const BbInsn *in = &list[call].in;
            if (in->mnemonic != M(CALL) || (is_noret_call && is_noret_call[call])) continue;
            if (in->count < 1 || in->op[0].type != OP_IMM) continue;
            const uint64_t tgt = list[call].off + (uint64_t)in->op[0].disp;
            const uint32_t k = callee_stack_args(tgt, callee_ctx);
            if (k == 0 || k == UINT32_MAX) continue;
            if (finite_walks < 64) {
                ++finite_walks;
                ++gen;
                nodes[call].seen = gen;
                nodes[0].work = call;
                int64_t w = tso_arg_walk(nodes, count, 1, gen);
                if (w > (int64_t)k) w = (int64_t)k;
                if (w > hi) hi = w;
            } else {
                if (k > rem_cap) rem_cap = k;
                nodes[rem_n++].work = call;
            }
        }
        if (rem_n) {
            ++gen;
            for (size_t j = 0; j < rem_n; ++j) nodes[nodes[j].work].seen = gen;
            int64_t w = tso_arg_walk(nodes, count, rem_n, gen);
            if (w > (int64_t)rem_cap) w = (int64_t)rem_cap;
            if (w > hi) hi = w;
        }
    }
done:
    free(nodes);
    return hi;
}

static inline int64_t tso_outgoing_prefix(const TsoInsn *list, size_t count,
                                          const uint8_t *is_noret_call, const uint8_t *tail,
                                          const uint64_t *jt_targets, size_t jt_count) {
    return tso_outgoing_prefix_sa(list, count, is_noret_call, tail, jt_targets, jt_count, NULL, NULL);
}

static inline void tso_compute_spill_band_sa(const TsoInsn *list, size_t count,
                                             int fp_candidate, uint64_t callee_saved_bytes,
                                             size_t pro_push_end, uint64_t fn_start,
                                             uint64_t fn_end, const uint8_t *is_noret_call,
                                             const uint8_t *in_tail_arr,
                                             TsoCalleeNoEscapeFn callee_noescape,
                                             TsoCalleeStackArgFn callee_stack_args,
                                             void *callee_ctx,
                                             const uint64_t *jt_targets, size_t jt_target_count,
                                             int all_jt_bounds_verified,
                                             int frame_depth_ok, uint64_t pro_depth,
                                             int saw_and_align, int has_body_rsp_mod,
                                             int has_any_non_noret_call,
                                             const uint64_t *targets, size_t target_count,
                                             TsoStackInfo *info) {
    if (!list || !count || !info || info->stack_private || !frame_depth_ok || has_body_rsp_mod)
        return;
    const int use_rbp = fp_candidate && !saw_and_align;
    int64_t frame_lo = 0, frame_hi = 0;
    if (use_rbp) {
        if (pro_depth <= callee_saved_bytes + 8) return;
        frame_lo = -(int64_t)(pro_depth - 8);
        frame_hi = -(int64_t)callee_saved_bytes;
    } else if (fp_candidate && saw_and_align) {
        if (pro_depth < 8) return;
        frame_lo = 0;
        frame_hi = (int64_t)pro_depth;
    } else {
        if (pro_depth <= callee_saved_bytes) return;
        frame_lo = 0;
        frame_hi = (int64_t)(pro_depth - callee_saved_bytes);
    }
    if (frame_lo >= frame_hi) return;
    const uint64_t frame_bottom = (use_rbp && pro_depth >= 8) ? (pro_depth - 8) : 0;

    /* Exclude outgoing stack argument area at [rsp + 0 .. out_arg_hi) when non-noreturn CALLs exist. */
    const int64_t out_arg_hi = has_any_non_noret_call ?
        tso_outgoing_prefix_sa(list, count, is_noret_call, in_tail_arr, jt_targets, jt_target_count,
                               callee_stack_args, callee_ctx) : 0;
    if (out_arg_hi < 0) return;
    const int64_t band_lo = frame_lo + out_arg_hi;
    if (band_lo >= frame_hi) return;

    TsoBandSeeds seeds = {.lowest = INT64_MAX, .targets = targets, .target_count = target_count};
    for (int r = 0; r < 16; ++r) seeds.direct[r] = INT64_MAX;
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        const int m = in->mnemonic;
        const int in_tail = in_tail_arr ? in_tail_arr[i] : 0;
        if (tso_is_string_insn(in)) return;
        if (in_tail && fp_candidate && tso_is_lea_rsp_rbp_cs(in, callee_saved_bytes)) continue;
        if (in_tail && fp_candidate && m == M(MOV) && in->count >= 2 &&
            tso_is_reg(&in->op[0], RSP) && tso_is_reg(&in->op[1], RBP))
            continue;
        for (int k = 0; k < in->count && k < 5; ++k) {
            const BbOp *op = &in->op[k];
            if (tso_is_reg(op, RSP) && !(fp_candidate && i == 1 && k == 1) &&
                !(k == 0 && (m == M(SUB) || m == M(ADD) || m == M(AND)))) {
                return; /* direct MOV reg, RSP or similar */
            }
            if (fp_candidate && tso_is_reg(op, RBP) &&
                !(i == 0 && k == 0) && !(i == 1 && k == 0) &&
                !(in_tail && m == M(POP) && k == 0)) {
                return; /* direct MOV reg, RBP or similar */
            }
            if (op->type != OP_AGEN) continue;
            const int touches_rsp = (op->base == RSP || op->index == RSP);
            const int touches_rbp = fp_candidate && (op->base == RBP || op->index == RBP);
            if (!touches_rsp && !touches_rbp) continue;
            if (op->segment || op->disp < -0x1000000 || op->disp > 0x1000000) return;
            if (saw_and_align && touches_rbp) return;
            if (op->index != 0xff &&
                (op->base != RSP || op->disp < 0 || touches_rbp ||
                 !tso_index_zero_extended(list, i, op->index, targets, target_count,
                                          jt_targets, jt_target_count))) return;
            if (m != M(LEA) || k != 1 || in->op[0].type != OP_REG || in->op[0].size < 4 ||
                in->op[0].kind != RK_GPR || in->op[0].reg >= 16) return;
            /* Normalize (base, disp) before taking the minimum. This folds
             * duplicate addresses without dropping any LEA definition. */
            const int64_t norm = op->disp - (use_rbp && op->base == RSP ? (int64_t)frame_bottom : 0);
            const int r = in->op[0].reg;
            if (norm < seeds.direct[r]) seeds.direct[r] = norm;
            if (norm < seeds.lowest) seeds.lowest = norm;
        }
    }
    int64_t band_hi = frame_hi;
    if (seeds.lowest != INT64_MAX) {
        int neg_arith = 0;
        if (!tso_taint_non_escaping_core_sa(list, count, fp_candidate, callee_saved_bytes, pro_push_end,
                fn_start, fn_end, is_noret_call, in_tail_arr, 0, callee_noescape,
                callee_stack_args, callee_ctx,
                0, jt_targets, jt_target_count, all_jt_bounds_verified, frame_depth_ok,
                frame_bottom, pro_depth, saw_and_align, 0, &seeds, &neg_arith) || neg_arith) return;
        if (seeds.escape_all || (seeds.escaped & seeds.derived)) {
            if (seeds.lowest < band_hi) band_hi = seeds.lowest;
        } else {
            for (int r = 0; r < 16; ++r)
                if ((seeds.escaped & (1u << r)) && seeds.direct[r] < band_hi)
                    band_hi = seeds.direct[r];
        }
    }
    if (band_lo < band_hi) {
        info->has_priv_spill_band = 1;
        info->spill_use_rbp = use_rbp;
        info->spill_lo = band_lo;
        info->spill_hi = band_hi;
    }
}

/* Detects a write-once __stack_chk_guard canary slot stored in the entry block and only
 * read/compared elsewhere (never address-taken, never overwritten). */
static inline void tso_detect_canary_slot(const TsoInsn *list, size_t count,
                                          const uint64_t *targets, size_t target_count,
                                          uint64_t guard_got, int fp_valid,
                                          int saw_and_align, uint64_t callee_saved_bytes,
                                          uint64_t pro_depth, int has_body_rsp_mod,
                                          int has_patch, TsoStackInfo *info) {
    if (!list || !count || !info || !guard_got || has_patch || has_body_rsp_mod || pro_depth < 8)
        return;
    if (info->stack_private) return;
    const int use_rbp = fp_valid && !saw_and_align;
    int64_t frame_lo = 0, frame_hi = 0;
    if (use_rbp) {
        if (pro_depth <= callee_saved_bytes + 8) return;
        frame_lo = -(int64_t)(pro_depth - 8);
        frame_hi = -(int64_t)callee_saved_bytes;
    } else if (fp_valid && saw_and_align) {
        frame_lo = 0;
        frame_hi = (int64_t)pro_depth;
    } else {
        if (pro_depth <= callee_saved_bytes) return;
        frame_lo = 0;
        frame_hi = (int64_t)(pro_depth - callee_saved_bytes);
    }
    const uint64_t frame_bottom = (use_rbp && pro_depth >= 8) ? (pro_depth - 8) : 0;

    uint16_t ptr_mask = 0, val_mask = 0;
    size_t store_idx = SIZE_MAX;
    int64_t cdisp = 0;
    const size_t scan_lim = count < 64 ? count : 64;
    for (size_t i = 0; i < scan_lim; ++i) {
        if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
        if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
        const BbInsn *in = &list[i].in;
        const int m = in->mnemonic;
        if (m == M(CALL) || m == M(JMP) || m == M(RET) || tso_is_cond_branch(m) ||
            m == M(INVALID) || m == M(UD2) || m == M(HLT))
            break;
        if (m == M(MOV) && in->count == 2 && in->op[0].type == OP_MEM && in->op[0].size == 8 &&
            !in->op[0].segment && in->op[0].index == 0xff && !in->lock &&
            in->op[1].type == OP_REG && in->op[1].kind == RK_GPR && in->op[1].size == 8 &&
            in->op[1].reg < 16 && ((val_mask >> in->op[1].reg) & 1u)) {
            const BbOp *d = &in->op[0];
            if ((use_rbp && d->base == RBP) || (!use_rbp && d->base == RSP)) {
                if (d->disp >= frame_lo && d->disp <= frame_hi - 8) {
                    if (store_idx != SIZE_MAX) return; /* ambiguous multiple canary stores */
                    store_idx = i;
                    cdisp = d->disp;
                }
            }
            if (store_idx == SIZE_MAX) return;
            continue;
        }
        /* Before the guard store, reject publication through another store,
         * and instructions with implicit writes that could clobber the guard. */
        if (store_idx == SIZE_MAX) {
            if (m != M(PUSH) && m != M(MOV) && m != M(LEA) && m != M(SUB) &&
                m != M(AND) && m != M(NOP) && m != M(ENDBR64) && m != M(XOR)) return;
            if (in->count && in->op[0].type == OP_MEM && m != M(NOP)) {
                int64_t lo, hi;
                if (m != M(MOV) || in->lock ||
                    !tso_mem_slot_range(&in->op[0], use_rbp, !use_rbp, frame_bottom, &lo, &hi) ||
                    lo < frame_lo || hi > frame_hi) return;
            }
        }
        if (m == M(MOV) && in->count == 2 && in->op[0].type == OP_REG && in->op[0].kind == RK_GPR &&
            in->op[0].size == 8 && in->op[0].reg < 16 && in->op[1].type == OP_MEM &&
            in->op[1].size == 8 && !in->op[1].segment && in->op[1].index == 0xff) {
            const int dreg = in->op[0].reg;
            const BbOp *src = &in->op[1];
            if (src->base == 0xfe && list[i].off + in->length + (uint64_t)src->disp == guard_got) {
                ptr_mask |= (uint16_t)(1u << dreg);
                val_mask &= (uint16_t)~(1u << dreg);
                continue;
            }
            if (src->base < 16 && src->disp == 0 && ((ptr_mask >> src->base) & 1u)) {
                val_mask |= (uint16_t)(1u << dreg);
                ptr_mask &= (uint16_t)~(1u << dreg);
                continue;
            }
            ptr_mask &= (uint16_t)~(1u << dreg);
            val_mask &= (uint16_t)~(1u << dreg);
            continue;
        }
        if (in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_GPR && in->op[0].reg < 16 &&
            m != M(CMP) && m != M(TEST) && m != M(BT)) {
            ptr_mask &= (uint16_t)~(1u << in->op[0].reg);
            val_mask &= (uint16_t)~(1u << in->op[0].reg);
        }
    }
    if (store_idx == SIZE_MAX) return;
    int load_safe = 1;
    /* A lower buffer can alias a later read. It cannot expose the initial
     * store before publication, but a direct address of the slot vetoes both. */
    for (size_t i = 0; i < count; ++i) {
        if (i == store_idx) continue;
        const BbInsn *in = &list[i].in;
        const int m = in->mnemonic;
        if (tso_is_string_insn(in)) return;
        for (int k = 0; k < in->count && k < 5; ++k) {
            const BbOp *op = &in->op[k];
            if (tso_is_reg(op, RSP) &&
                !(fp_valid && i == 1 && k == 1 && m == M(MOV)) &&
                !(k == 0 && (m == M(SUB) || m == M(ADD) || m == M(AND))) &&
                !(fp_valid && m == M(MOV) && in->count == 2 && k == 0 &&
                  tso_is_reg(&in->op[1], RBP))) {
                return; /* direct copy/escape of RSP */
            }
            if (fp_valid && tso_is_reg(op, RBP) &&
                !(i == 0 && k == 0 && m == M(PUSH)) &&
                !(i == 1 && k == 0 && m == M(MOV)) &&
                !(m == M(POP) && k == 0) &&
                !(m == M(MOV) && in->count == 2 && k == 1 &&
                  tso_is_reg(&in->op[0], RSP))) {
                return; /* direct copy/escape of RBP */
            }
            if (op->type == OP_AGEN) {
                const int touches_rsp = (op->base == RSP || op->index == RSP);
                const int touches_rbp = fp_valid && (op->base == RBP || op->index == RBP);
                if (!touches_rsp && !touches_rbp) continue;
                if (saw_and_align && touches_rbp) return;
                if (op->segment || op->index != 0xff || op->disp < -0x1000000 ||
                    op->disp > 0x1000000) return;
                int64_t lo = 0;
                if (use_rbp && op->base == RBP) lo = op->disp;
                else if (use_rbp && op->base == RSP) lo = -(int64_t)frame_bottom + op->disp;
                else if (!use_rbp && op->base == RSP) lo = op->disp;
                else return;
                if (lo >= cdisp && lo < cdisp + 8) return;
                /* A higher seed can still be adjusted back to the guard.
                 * Require the derived-pointer proof for the entire load. */
                if (lo < cdisp || !info->has_priv_spill_band || info->spill_use_rbp != use_rbp ||
                    info->spill_lo > cdisp || info->spill_hi < cdisp + 8) load_safe = 0;
                continue;
            }
            if (op->type != OP_MEM) continue;
            int64_t lo = 0, hi = 0;
            if (!tso_mem_slot_range(op, use_rbp, !use_rbp, frame_bottom, &lo, &hi)) {
                if ((tso_is_mem_base_or_index(op, RSP) ||
                     (fp_valid && tso_is_mem_base_or_index(op, RBP))) &&
                    (in->lock || (k == 0 && !tso_is_readonly_mem_insn(m)))) return;
                continue;
            }
            if (lo < cdisp + 8 && hi > cdisp) {
                if (op->segment || in->lock) return;
                if (m == M(XCHG) || m == M(XADD) || m == M(CMPXCHG) ||
                    m == M(CMPXCHG8B) || m == M(CMPXCHG16B))
                    return;
                if (k == 0 && !tso_is_readonly_mem_insn(m)) return;
            }
        }
    }
    info->canary_prologue_plain = load_safe;
    info->canary_store_off = list[store_idx].off;
    info->has_canary_slot = load_safe;
    info->canary_use_rbp = use_rbp;
    info->canary_disp = cdisp;
}

/* Computes a sound local upper bound on incoming caller stack-argument bytes
 * [entry_rsp + 8, entry_rsp + 8 + N) read by this function, or UINT32_MAX if unknown/unbounded
 * (escaping RSP/RBP, indexed [rbp+idx]/[rsp+idx], unverified indirect tail, computed jump, etc.).
 * Direct out-of-function tail-call targets must be propagated via fixed point by the caller. */
static inline uint32_t tso_local_max_stack_arg_bytes(const TsoInsn *list, size_t count,
                                                     const uint64_t *targets, size_t target_count,
                                                     int computed_jump, uint64_t fn_start,
                                                     uint64_t fn_end, int has_patch, int has_interp,
                                                     const uint64_t *jt_targets, size_t jt_target_count,
                                                     int all_jt_bounds_verified) {
    if (!list || !count || computed_jump || has_patch || has_interp) return UINT32_MAX;
    const int fp_candidate = count >= 2 &&
        list[0].in.mnemonic == M(PUSH) && list[0].in.count >= 1 &&
        tso_is_reg(&list[0].in.op[0], RBP) && list[0].in.op[0].size == 8 &&
        list[1].in.mnemonic == M(MOV) && list[1].in.count >= 2 &&
        tso_is_reg(&list[1].in.op[0], RBP) && tso_is_reg(&list[1].in.op[1], RSP) &&
        list[1].in.op[0].size == 8 && list[1].in.op[1].size == 8 &&
        !tso_has_target(targets, target_count, list[1].off);
    size_t pro_push_end = fp_candidate ? 2 : 0;
    uint64_t callee_saved_bytes = 0;
    for (size_t i = pro_push_end; i < count; ++i) {
        if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
        if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
        const BbInsn *in = &list[i].in;
        if (in->mnemonic == M(NOP)) { pro_push_end = i + 1; continue; }
        if (in->mnemonic == M(PUSH) && in->count >= 1 && tso_is_gpr64(&in->op[0]) &&
            in->op[0].reg != RSP) {
            callee_saved_bytes += 8;
            pro_push_end = i + 1;
            continue;
        }
        break;
    }
    size_t pro_end = 0;
    uint64_t pro_depth = 0;
    int saw_and_align = 0;
    for (size_t i = 0; i < count; ++i) {
        if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
        if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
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
        if (fp_candidate && !saw_and_align && m == M(AND) && in->count >= 2 &&
            tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
            in->op[1].type == OP_IMM && in->op[1].disp <= -16 && in->op[1].disp >= -4096 &&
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
    uint64_t max_bytes = 0;
    const int jt_ok = all_jt_bounds_verified && jt_target_count > 0 && jt_targets != NULL;
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        const int m = in->mnemonic;
        if (tso_is_dangerous_insn(in)) return UINT32_MAX;
        if (m == M(UD2) || m == M(HLT) || m == M(RET)) continue;
        const int in_tail_direct = tso_is_epilogue_tail_cs(list, count, i, NULL, 0,
                                                           targets, target_count, fn_start, fn_end,
                                                           fp_candidate, callee_saved_bytes);
        if (m == M(JMP)) {
            if (in->count < 1) return UINT32_MAX;
            if (in->op[0].type != OP_IMM) {
                /* Any indirect tail call is unverified for incoming stack-arg propagation. */
                if (!jt_ok || tso_is_epilogue_indirect_tail_at(list, count, i, targets, target_count))
                    return UINT32_MAX;
            }
            continue;
        }
        int modifies_rsp = 0, dummy_cs = 0;
        const int esc = tso_check_insn_escape_ex(in, fp_candidate && i == 0, fp_candidate && i == 1,
                                                 fp_candidate, in_tail_direct, 0, i < pro_push_end,
                                                 i >= pro_end, saw_and_align, pro_depth,
                                                 callee_saved_bytes, &modifies_rsp, &dummy_cs, NULL);
        if (esc != 1) return UINT32_MAX;
        if (i >= pro_end && modifies_rsp && !in_tail_direct) return UINT32_MAX;
        for (int k = 0; k < in->count && k < 5; ++k) {
            const BbOp *op = &in->op[k];
            if (op->type != OP_MEM) continue;
            const int touches_rsp = tso_is_mem_base_or_index(op, RSP);
            const int touches_rbp = fp_candidate && tso_is_mem_base_or_index(op, RBP);
            if (!touches_rsp && !touches_rbp) continue;
            if (op->segment || op->index != 0xff || op->size == 0 || op->disp > INT32_MAX)
                return UINT32_MAX;
            if (touches_rbp && op->base == RBP) {
                const int64_t end_off = op->disp + (int64_t)op->size;
                if (end_off > 16) {
                    const uint64_t nbytes = (uint64_t)(end_off - 16);
                    if (nbytes > max_bytes) max_bytes = nbytes;
                }
            } else if (touches_rsp && op->base == RSP) {
                const int64_t end_off = op->disp + (int64_t)op->size;
                if (saw_and_align) {
                    if (op->disp < 0 || end_off > (int64_t)pro_depth) return UINT32_MAX;
                } else {
                    const int64_t base_off = (int64_t)pro_depth + 8;
                    if (end_off > base_off) {
                        const uint64_t nbytes = (uint64_t)(end_off - base_off);
                        if (nbytes > max_bytes) max_bytes = nbytes;
                    }
                }
            } else {
                return UINT32_MAX;
            }
        }
    }
    return max_bytes >= UINT32_MAX ? UINT32_MAX : (uint32_t)max_bytes;
}

static inline TsoStackInfo analyze_stack_frame_ip_guard_sa(const TsoInsn *list, size_t count,
                                                           const uint64_t *targets, size_t target_count,
                                                           const TsoPatchSpan *patches, size_t patch_count,
                                                           int computed_jump, uint64_t fn_start,
                                                           uint64_t fn_end,
                                                           const uint8_t *is_noret_call, int has_interp,
                                                           TsoCalleeNoEscapeFn callee_noescape,
                                                           TsoCalleeStackArgFn callee_stack_args,
                                                           void *callee_ctx,
                                                           const uint64_t *jt_targets,
                                                           size_t jt_target_count,
                                                           int all_jt_bounds_verified,
                                                           uint64_t guard_got) {
    TsoStackInfo info;
    memset(&info, 0, sizeof(info));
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
    int saw_and_align = 0;
    if (pro_ok) {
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
    int soft_escape = 0;
    int cs_ok = !computed_jump && saw_any_push;
    int cs_used_rsp_agen = 0;
    int frame_depth_ok = pro_ok && pro_depth > 0;
    int has_any_call = 0;
    int has_body_rsp_mod = 0;
    int has_bad_tail = 0;
    int has_ind_jmp = computed_jump;
    int has_unverified_ind_jmp = computed_jump;
    int has_dangerous = has_interp;
    int has_hard_dangerous = has_interp;
    const int jt_ok = !computed_jump && all_jt_bounds_verified && jt_target_count > 0 && jt_targets != NULL;
    uint8_t *in_tail_arr = NULL;
    uint8_t stack_tail_buf[1024];
    if (count <= sizeof(stack_tail_buf)) in_tail_arr = stack_tail_buf;
    else in_tail_arr = (uint8_t *)malloc(count);

    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        const int is_pro_push = fp_candidate && i == 0;
        const int is_pro_mov = fp_candidate && i == 1;
        const int in_pro_push = i < pro_push_end;
        int in_tail_direct = tso_is_epilogue_tail_cs(list, count, i, patches, patch_count,
                                                       targets, target_count, fn_start, fn_end,
                                                       fp_candidate, callee_saved_bytes);
        int in_tail_ind = tso_is_epilogue_indirect_tail_at(list, count, i, targets, target_count);
        if (in_tail_ind) {
            size_t ts = i;
            while (ts > 0 && in_tail_arr && in_tail_arr[ts - 1] &&
                   list[ts - 1].off + list[ts - 1].in.length == list[ts].off)
                --ts;
            if (!tso_tail_restores_rsp(list, count, ts, i, fp_candidate, saw_and_align,
                                       pro_depth, callee_saved_bytes)) {
                in_tail_ind = 0;
                in_tail_direct = 0;
                has_bad_tail = 1;
                has_unverified_ind_jmp = 1;
                full_ok = 0;
                frame_depth_ok = 0;
            }
        }
        const int in_tail = in_tail_direct || in_tail_ind;
        if (in_tail_arr) in_tail_arr[i] = (uint8_t)in_tail;
        if (in->mnemonic == M(CALL)) has_any_call = 1;
        if (tso_is_dangerous_insn(in)) has_dangerous = 1;
        if (tso_is_hard_dangerous_insn(in)) has_hard_dangerous = 1;
        if (in->mnemonic == M(JMP) && in->count >= 1 && in->op[0].type != OP_IMM) {
            has_ind_jmp = 1;
            if (!in_tail && !jt_ok) has_unverified_ind_jmp = 1;
        }
        if (tso_is_out_of_func_jmp(list[i].off, in, fn_start, fn_end)) {
            if (!in_tail_direct) {
                has_bad_tail = 1;
            } else {
                /* Find the start of the contiguous epilogue tail ending at i. */
                size_t ts = i;
                while (ts > 0 && in_tail_arr && in_tail_arr[ts - 1] &&
                       list[ts - 1].off + list[ts - 1].in.length == list[ts].off)
                    --ts;
                if (!tso_tail_restores_rsp(list, count, ts, i, fp_candidate, saw_and_align,
                                           pro_depth, callee_saved_bytes))
                    has_bad_tail = 1;
            }
        }
        int modifies_rsp = 0;
        const int esc = tso_check_insn_escape_ex(in, is_pro_push, is_pro_mov, fp_candidate,
                                                 in_tail_direct, 0, in_pro_push, i >= pro_end,
                                                 saw_and_align, pro_depth, callee_saved_bytes,
                                                 &modifies_rsp, &cs_ok, &cs_used_rsp_agen);
        if (esc == 0) full_ok = 0;
        else if (esc == 2) soft_escape = 1;
        if (i >= pro_end && modifies_rsp && !in_tail_direct) {
            frame_depth_ok = 0;
            has_body_rsp_mod = 1;
        }
    }
    for (size_t p = 0; p < patch_count; ++p) {
        for (size_t k = 0; k < patches[p].count; ++k) {
            const BbInsn *in = &patches[p].insns[k].in;
            if (in->mnemonic == M(CALL)) has_any_call = 1;
            if (tso_is_dangerous_insn(in)) has_dangerous = 1;
            if (tso_is_hard_dangerous_insn(in)) has_hard_dangerous = 1;
            if (in->mnemonic == M(JMP) && in->count >= 1 && in->op[0].type != OP_IMM) {
                has_ind_jmp = 1;
                has_unverified_ind_jmp = 1;
            }
            if (tso_is_out_of_func_jmp(patches[p].insns[k].off, in, fn_start, fn_end)) has_bad_tail = 1;
            int modifies_rsp = 0;
            const int esc = tso_check_insn_escape_ex(in, 0, 0, fp_candidate, 0, 1, 0, 0,
                                                     saw_and_align, pro_depth, callee_saved_bytes,
                                                     &modifies_rsp, &cs_ok, &cs_used_rsp_agen);
            if (esc == 0) full_ok = 0;
            else if (esc == 2) soft_escape = 1;
            if (modifies_rsp) {
                frame_depth_ok = 0;
                has_body_rsp_mod = 1;
            }
        }
    }

    if (cs_used_rsp_agen && !frame_depth_ok) cs_ok = 0;

    const int is_leaf_cand = !has_any_call && !has_body_rsp_mod && !has_bad_tail &&
                             !has_ind_jmp && !has_dangerous && !computed_jump;
    int leaf_lea_priv = 0;
    if (full_ok && soft_escape && !has_interp && !computed_jump && patch_count == 0 &&
        !has_unverified_ind_jmp && !has_hard_dangerous && in_tail_arr) {
        const uint64_t frame_bottom = (fp_candidate && frame_depth_ok && !saw_and_align && pro_depth >= 8)
                                          ? (pro_depth - 8)
                                          : 0;
        if (tso_taint_non_escaping_sa(list, count, fp_candidate, callee_saved_bytes,
                                      pro_push_end, fn_start, fn_end, is_noret_call,
                                      in_tail_arr, 0, callee_noescape, callee_stack_args, callee_ctx,
                                      computed_jump, jt_targets, jt_target_count,
                                      all_jt_bounds_verified,
                                      frame_depth_ok, frame_bottom,
                                      frame_depth_ok ? pro_depth : 0,
                                      saw_and_align, is_leaf_cand)) {
            leaf_lea_priv = 1;
        }
    }

    int has_any_non_noret_call = 0;
    for (size_t i = 0; i < count; ++i) {
        if (list[i].in.mnemonic == M(CALL) && !(is_noret_call && is_noret_call[i])) {
            has_any_non_noret_call = 1;
            break;
        }
    }
    if (!full_ok || (soft_escape && !leaf_lea_priv)) {
        if (full_ok && !has_interp && !computed_jump && patch_count == 0 &&
            !has_unverified_ind_jmp && !has_hard_dangerous && !has_body_rsp_mod &&
            frame_depth_ok && in_tail_arr) {
            tso_compute_spill_band_sa(list, count, fp_candidate, callee_saved_bytes, pro_push_end,
                                      fn_start, fn_end, is_noret_call, in_tail_arr,
                                      callee_noescape, callee_stack_args, callee_ctx,
                                      jt_targets, jt_target_count, all_jt_bounds_verified,
                                      frame_depth_ok, pro_depth, saw_and_align, has_body_rsp_mod,
                                      has_any_non_noret_call, targets, target_count, &info);
        }
    }

    if (in_tail_arr && in_tail_arr != stack_tail_buf) free(in_tail_arr);

    if (full_ok && (!soft_escape || leaf_lea_priv)) {
        info.stack_private = 1;
        info.fp_valid = fp_candidate;
        info.frame_depth = frame_depth_ok ? pro_depth : 0;
        info.leaf_lea_private = leaf_lea_priv;
        if (!has_any_call && !has_body_rsp_mod && !has_bad_tail && !has_ind_jmp &&
            !has_dangerous && !computed_jump) {
            info.is_leaf = 1;
        }
    }
    if (cs_ok) {
        info.callee_save_private = 1;
        info.callee_save_fp = fp_candidate;
        info.pro_push_end = pro_push_end;
        info.callee_saved_bytes = callee_saved_bytes;
    }
    if (!info.stack_private && guard_got && !has_interp && !computed_jump && patch_count == 0 &&
        !has_unverified_ind_jmp && !has_hard_dangerous && !has_body_rsp_mod && frame_depth_ok) {
        tso_detect_canary_slot(list, count, targets, target_count, guard_got,
                               fp_candidate, saw_and_align, callee_saved_bytes,
                               pro_depth, has_body_rsp_mod, (int)patch_count, &info);
    }
    return info;
}

static inline TsoStackInfo analyze_stack_frame_ip_guard(const TsoInsn *list, size_t count,
                                                        const uint64_t *targets, size_t target_count,
                                                        const TsoPatchSpan *patches, size_t patch_count,
                                                        int computed_jump, uint64_t fn_start,
                                                        uint64_t fn_end,
                                                        const uint8_t *is_noret_call, int has_interp,
                                                        TsoCalleeNoEscapeFn callee_noescape,
                                                        void *callee_ctx,
                                                        const uint64_t *jt_targets,
                                                        size_t jt_target_count,
                                                        int all_jt_bounds_verified,
                                                        uint64_t guard_got) {
    return analyze_stack_frame_ip_guard_sa(list, count, targets, target_count, patches, patch_count,
                                           computed_jump, fn_start, fn_end, is_noret_call, has_interp,
                                           callee_noescape, NULL, callee_ctx, jt_targets,
                                           jt_target_count, all_jt_bounds_verified, guard_got);
}

static inline TsoStackInfo analyze_stack_frame_ip(const TsoInsn *list, size_t count,
                                                  const uint64_t *targets, size_t target_count,
                                                  const TsoPatchSpan *patches, size_t patch_count,
                                                  int computed_jump, uint64_t fn_start,
                                                  uint64_t fn_end,
                                                  const uint8_t *is_noret_call, int has_interp,
                                                  TsoCalleeNoEscapeFn callee_noescape,
                                                  void *callee_ctx,
                                                  const uint64_t *jt_targets,
                                                  size_t jt_target_count,
                                                  int all_jt_bounds_verified) {
    return analyze_stack_frame_ip_guard(list, count, targets, target_count, patches, patch_count,
                                        computed_jump, fn_start, fn_end, is_noret_call, has_interp,
                                        callee_noescape, callee_ctx, jt_targets, jt_target_count,
                                        all_jt_bounds_verified, 0);
}

static inline TsoStackInfo analyze_stack_frame_ex(const TsoInsn *list, size_t count,
                                                  const uint64_t *targets, size_t target_count,
                                                  const TsoPatchSpan *patches, size_t patch_count,
                                                  int computed_jump, uint64_t fn_start,
                                                  uint64_t fn_end,
                                                  const uint8_t *is_noret_call, int has_interp) {
    return analyze_stack_frame_ip(list, count, targets, target_count, patches, patch_count,
                                  computed_jump, fn_start, fn_end, is_noret_call, has_interp,
                                  NULL, NULL, NULL, 0, 0);
}

static inline TsoStackInfo analyze_stack_frame(const TsoInsn *list, size_t count,
                                               const uint64_t *targets, size_t target_count,
                                               const TsoPatchSpan *patches, size_t patch_count,
                                               int computed_jump, uint64_t fn_start,
                                               uint64_t fn_end) {
    return analyze_stack_frame_ip(list, count, targets, target_count, patches, patch_count,
                                  computed_jump, fn_start, fn_end, NULL, 0, NULL, NULL,
                                  NULL, 0, 0);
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
    if (op->type != OP_MEM || op->segment || op->index != 0xff || op->size == 0)
        return 0;
    const int64_t d = op->disp;
    if (info.stack_private) {
        if (op->base == RBP && info.fp_valid)
            return d < 0 && d >= -0x1000000 && d + (int64_t)op->size <= 0;
        if (op->base == RSP) {
            if (info.frame_depth > 0 && d >= 0 && (uint64_t)d < info.frame_depth &&
                (uint64_t)op->size <= info.frame_depth - (uint64_t)d)
                return 1;
            if (info.is_leaf && d >= -128 && d < 0 && d + (int64_t)op->size <= 0)
                return 1;
        }
        return 0;
    }
    if (info.canary_prologue_plain && op->size == 8 && d == info.canary_disp &&
        ((info.canary_use_rbp && op->base == RBP) || (!info.canary_use_rbp && op->base == RSP))) {
        return info.has_canary_slot;
    }
    if (info.has_priv_spill_band &&
        ((info.spill_use_rbp && op->base == RBP) || (!info.spill_use_rbp && op->base == RSP))) {
        if (d >= info.spill_lo && d + (int64_t)op->size <= info.spill_hi)
            return 1;
    }
    return 0;
}

#endif /* BB_TSO_STACK_H */
