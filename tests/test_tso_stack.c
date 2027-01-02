/* tests/test_tso_stack.c: unit tests for tools/recomp/tso_stack.h */
#include "cpu/cpu_internal.h"
#include "tso_stack.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static BbOp mk_reg(int reg, int size) {
    BbOp o;
    memset(&o, 0, sizeof(o));
    o.type = OP_REG;
    o.kind = RK_GPR;
    o.reg = (uint8_t)reg;
    o.size = (uint8_t)size;
    return o;
}

static BbOp mk_imm(int64_t v, int size) {
    BbOp o;
    memset(&o, 0, sizeof(o));
    o.type = OP_IMM;
    o.disp = v;
    o.size = (uint8_t)size;
    return o;
}

static BbOp mk_mem(int base, int64_t disp, int size) {
    BbOp o;
    memset(&o, 0, sizeof(o));
    o.type = OP_MEM;
    o.base = (uint8_t)base;
    o.index = 0xff;
    o.disp = disp;
    o.size = (uint8_t)size;
    return o;
}

static BbOp mk_agen(int base, int64_t disp) {
    BbOp o;
    memset(&o, 0, sizeof(o));
    o.type = OP_AGEN;
    o.base = (uint8_t)base;
    o.index = 0xff;
    o.disp = disp;
    o.size = 8;
    return o;
}

static TsoInsn mk_in(uint64_t off, int mnemonic, int count, BbOp o0, BbOp o1) {
    TsoInsn ti;
    memset(&ti, 0, sizeof(ti));
    ti.off = off;
    ti.in.mnemonic = mnemonic;
    ti.in.count = (uint8_t)count;
    ti.in.length = 4;
    if (count >= 1) ti.in.op[0] = o0;
    if (count >= 2) ti.in.op[1] = o1;
    return ti;
}

static BbOp none_op(void) {
    BbOp o;
    memset(&o, 0, sizeof(o));
    return o;
}

static void test_pure_fp_and_bounds(void) {
    TsoInsn list[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RBP, -8, 8), mk_reg(RDI, 8)),
        mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x20, 16), mk_reg(RAX, 8)),
        mk_in(0x14, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RBP, 16, 8)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(list, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24);
    assert(s.stack_private == 1);
    assert(s.fp_valid == 1);
    assert(s.frame_depth == 0x48);
    BbOp rbp_m8 = mk_mem(RBP, -8, 8);
    BbOp rbp_m20 = mk_mem(RBP, -0x20, 16);
    BbOp rbp_p16 = mk_mem(RBP, 16, 8);
    BbOp rbp_straddle = mk_mem(RBP, -4, 8);
    assert(tso_op_is_priv_stack(s, &rbp_m8) == 1);
    assert(tso_op_is_priv_stack(s, &rbp_m20) == 1);
    assert(tso_op_is_priv_stack(s, &rbp_p16) == 0);
    assert(tso_op_is_priv_stack(s, &rbp_straddle) == 0);
}

static void test_lea_and_rsp_escapes(void) {
    TsoInsn lea_rbp[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)),
        mk_in(0x0c, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x10, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s1 = analyze_stack_frame(lea_rbp, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18);
    assert(s1.stack_private == 0);

    TsoInsn mov_rsp[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(MOV), 2, mk_reg(RDI, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s2 = analyze_stack_frame(mov_rsp, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14);
    assert(s2.stack_private == 0);

    TsoInsn push_rsp[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RSP, 8), none_op()),
        mk_in(0x04, M(POP), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x08, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s3 = analyze_stack_frame(push_rsp, 3, NULL, 0, NULL, 0, 0, 0x00, 0x0c);
    assert(s3.stack_private == 0);
}

static void test_fixed_rsp_depth_and_straddle(void) {
    TsoInsn list[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x30, 4)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, 0x10, 8), mk_reg(RDI, 8)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x30, 4)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(list, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10);
    assert(s.stack_private == 1);
    assert(s.fp_valid == 0);
    assert(s.frame_depth == 0x30);
    BbOp ok = mk_mem(RSP, 0x10, 8);
    BbOp straddle = mk_mem(RSP, 0x2c, 8);
    BbOp above = mk_mem(RSP, 0x38, 8);
    BbOp neg = mk_mem(RSP, -8, 8);
    BbOp neg_oob = mk_mem(RSP, -132, 4);
    assert(tso_op_is_priv_stack(s, &ok) == 1);
    assert(tso_op_is_priv_stack(s, &straddle) == 0);
    assert(tso_op_is_priv_stack(s, &above) == 0);
    assert(s.is_leaf == 1);
    assert(tso_op_is_priv_stack(s, &neg) == 1);
    assert(tso_op_is_priv_stack(s, &neg_oob) == 0);
}

static void test_mid_body_push_pop(void) {
    TsoInsn list[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x10, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x14, M(MOV), 2, mk_mem(RBP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(list, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24);
    assert(s.stack_private == 1);
    assert(s.fp_valid == 1);
    assert(s.frame_depth == 0); /* mid-body push/pop invalidates [rsp+disp] depth */
    BbOp rbp_m8 = mk_mem(RBP, -8, 8);
    BbOp rsp_p8 = mk_mem(RSP, 8, 8);
    assert(tso_op_is_priv_stack(s, &rbp_m8) == 1);
    assert(tso_op_is_priv_stack(s, &rsp_p8) == 0);
}

static void test_pop_rbp_then_mem_and_patch_and_computed_and_lock(void) {
    /* pop rbp followed by [rbp-8] */
    TsoInsn pop_use[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RBP, -8, 8)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(pop_use, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);

    /* active patch with lea [rbp-0x10] */
    TsoInsn clean[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(NOP), 0, none_op(), none_op()),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    TsoInsn pins[] = {
        mk_in(0x08, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x10)),
    };
    TsoPatchSpan ps = {pins, 1, 2};
    assert(analyze_stack_frame(clean, 5, NULL, 0, &ps, 1, 0, 0x00, 0x14).stack_private == 0);

    /* computed_jump disables fp_valid and frame_depth */
    TsoInsn cj[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x10, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo scj = analyze_stack_frame(cj, 6, NULL, 0, NULL, 0, 1, 0x00, 0x18);
    assert(scj.fp_valid == 0 && scj.frame_depth == 0);

    /* lock add [rbp-8], 1 disables stack_private */
    TsoInsn lck[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(ADD), 2, mk_mem(RBP, -8, 8), mk_imm(1, 1)),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    lck[2].in.lock = 1;
    assert(analyze_stack_frame(lck, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);
}

static void test_edge_cases(void) {
    /* 1. Prologue push [rsp+0x10] reads caller's arg before final depth is reached. */
    TsoInsn push_mem[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x04, M(PUSH), 1, mk_mem(RSP, 0x10, 8), none_op()),
        mk_in(0x08, M(PUSH), 1, mk_imm(0, 8), none_op()),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x18, 4)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(push_mem, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).frame_depth == 0);

    /* 2. Live patch inside epilogue tail invalidates frame_depth. */
    TsoInsn epi_patch[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x08, M(NOP), 0, none_op(), none_op()),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    TsoInsn epins[] = { mk_in(0x08, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RSP, 0x10, 8)) };
    TsoPatchSpan eps = {epins, 1, 2};
    assert(analyze_stack_frame(epi_patch, 4, NULL, 0, &eps, 1, 0, 0x00, 0x10).frame_depth == 0);

    /* 3. 32-bit mov ebp, esp is NOT a valid 64-bit frame pointer. */
    TsoInsn fp32[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 4), mk_reg(RSP, 4)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sfp32 = analyze_stack_frame(fp32, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10);
    assert(sfp32.fp_valid == 0 && sfp32.stack_private == 0);

    /* 4. LEAVE + out-of-function tail-call JMP is a valid epilogue tail. */
    TsoInsn leave_tail[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x10, M(JMP), 1, mk_imm(0x1000, 4), none_op()),
    };
    TsoStackInfo slt = analyze_stack_frame(leave_tail, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14);
    assert(slt.stack_private == 1 && slt.fp_valid == 1 && slt.frame_depth == 0x28);

    /* 5. rsp-only computed jump clears frame_depth. */
    TsoInsn cj_rsp[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x08, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo scjr = analyze_stack_frame(cj_rsp, 3, NULL, 0, NULL, 0, 1, 0x00, 0x0c);
    assert(scjr.stack_private == 1 && scjr.frame_depth == 0);

    /* 6. Vector MOVSD is allowed; string MOVSD (no vec ops) rejects. */
    BbOp xmm0; memset(&xmm0, 0, sizeof(xmm0)); xmm0.type = OP_REG; xmm0.kind = RK_VEC; xmm0.reg = 0; xmm0.size = 8;
    TsoInsn vmovsd[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x10, 4)),
        mk_in(0x04, M(MOVSD), 2, xmm0, mk_mem(RSP, 0, 8)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x10, 4)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(vmovsd, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10).frame_depth == 0x10);
    TsoInsn smovsd[] = {
        mk_in(0x00, M(MOVSD), 0, none_op(), none_op()),
        mk_in(0x04, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo ssm = analyze_stack_frame(smovsd, 2, NULL, 0, NULL, 0, 0, 0x00, 0x08);
    assert(ssm.stack_private == 1 && ssm.leaf_lea_private == 1 && ssm.is_leaf == 0 && ssm.callee_save_private == 0);

    /* 7. PUSHFQ / POPFQ modify RSP and clear frame_depth. */
    TsoInsn popfq_fn[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x18, 4)),
        mk_in(0x04, M(POPFQ), 0, none_op(), none_op()),
        mk_in(0x08, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RSP, 0x10, 8)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(popfq_fn, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10).frame_depth == 0);
    TsoInsn pushfq_fn[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x18, 4)),
        mk_in(0x04, M(PUSHFQ), 0, none_op(), none_op()),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(pushfq_fn, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10).frame_depth == 0);

    /* 8. Overlapping/non-contiguous decodes stop epilogue and prologue walks. */
    TsoInsn epi_ov[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x06, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(epi_ov, 3, NULL, 0, NULL, 0, 0, 0x00, 0x0a).frame_depth == 0);
    TsoInsn pro_ov[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x02, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x06, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0a, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x0e, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(pro_ov, 5, NULL, 0, NULL, 0, 0, 0x00, 0x12).frame_depth == 0);

    /* 9. 32-bit sub esp, 0x20 is not an 8-byte RSP adjustment and disables stack_private. */
    TsoInsn sub32[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 4), mk_imm(0x20, 4)),
        mk_in(0x04, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(sub32, 2, NULL, 0, NULL, 0, 0, 0x00, 0x08).stack_private == 0);

    /* 10. Segment-prefixed [rbp-8] and [rsp+8], XCHG [rbp-8] and [rsp+8], and VMASKMOVDQU disable both modes. */
    BbOp seg_rbp = mk_mem(RBP, -8, 8);
    seg_rbp.segment = 1; /* FS */
    TsoInsn seg_fn[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(MOV), 2, mk_reg(RAX, 8), seg_rbp),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sseg = analyze_stack_frame(seg_fn, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14);
    assert(sseg.stack_private == 0 && sseg.callee_save_private == 0);

    BbOp seg_rsp = mk_mem(RSP, 8, 8);
    seg_rsp.segment = 1; /* FS */
    TsoInsn seg_rsp_fn[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x04, M(SUB), 2, mk_reg(RSP, 8), mk_imm(16, 4)),
        mk_in(0x08, M(MOV), 2, mk_reg(RAX, 8), seg_rsp),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(16, 4)),
        mk_in(0x10, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sseg_rsp = analyze_stack_frame(seg_rsp_fn, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18);
    assert(sseg_rsp.stack_private == 0 && sseg_rsp.callee_save_private == 0);

    TsoInsn xchg_fn[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(XCHG), 2, mk_mem(RBP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sxchg = analyze_stack_frame(xchg_fn, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14);
    assert(sxchg.stack_private == 0 && sxchg.callee_save_private == 0);

    TsoInsn xchg_rsp_fn[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x04, M(SUB), 2, mk_reg(RSP, 8), mk_imm(16, 4)),
        mk_in(0x08, M(XCHG), 2, mk_mem(RSP, 8, 8), mk_reg(RAX, 8)),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(16, 4)),
        mk_in(0x10, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sxchg_rsp = analyze_stack_frame(xchg_rsp_fn, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18);
    assert(sxchg_rsp.stack_private == 0 && sxchg_rsp.callee_save_private == 0);

    TsoInsn vmask_fn[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(VMASKMOVDQU), 2, xmm0, xmm0),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo svm = analyze_stack_frame(vmask_fn, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14);
    assert(svm.stack_private == 0 && svm.callee_save_private == 0);

    /* 11. 32-bit and esp, -16 disables stack_private and callee_save_private. */
    TsoInsn and32[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x04, M(AND), 2, mk_reg(RSP, 4), mk_imm(-16, 4)),
        mk_in(0x08, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sand32 = analyze_stack_frame(and32, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10);
    assert(sand32.stack_private == 0 && sand32.callee_save_private == 0);
}

static void test_callee_save_private(void) {
    /* 1. Safe LEA [rbp - 0x40] strictly below 16B saved regs (r15, r14) passed to CALL: accepted for callee_save_private. */
    TsoInsn safe[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x0c, M(PUSH), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x10, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)),
        mk_in(0x18, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x20, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x24, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x28, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x2c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(safe, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30);
    assert(s.stack_private == 0);
    assert(s.callee_save_private == 1);
    assert(s.callee_save_fp == 1);
    assert(s.pro_push_end == 4);
    assert(s.callee_saved_bytes == 16);
    assert(tso_is_callee_save_insn(s, safe, 12, 0, NULL, 0, NULL, 0, 0x00, 0x30) == 1);
    assert(tso_is_callee_save_insn(s, safe, 12, 2, NULL, 0, NULL, 0, 0x00, 0x30) == 1);
    assert(tso_is_callee_save_insn(s, safe, 12, 3, NULL, 0, NULL, 0, 0x00, 0x30) == 1);
    assert(tso_is_callee_save_insn(s, safe, 12, 8, NULL, 0, NULL, 0, 0x00, 0x30) == 1);
    assert(tso_is_callee_save_insn(s, safe, 12, 9, NULL, 0, NULL, 0, 0x00, 0x30) == 1);
    assert(tso_is_callee_save_insn(s, safe, 12, 10, NULL, 0, NULL, 0, 0x00, 0x30) == 1);
    /* Non-push/pop instructions return 0. */
    assert(tso_is_callee_save_insn(s, safe, 12, 1, NULL, 0, NULL, 0, 0x00, 0x30) == 0);
    assert(tso_is_callee_save_insn(s, safe, 12, 5, NULL, 0, NULL, 0, 0x00, 0x30) == 0);

    /* 2. LEA into saved-reg slot [rbp - 0x10] (exact boundary), [rbp - 8], [rbp + 0], [rbp + 16]: rejected. */
    const int64_t bad_disps[] = { -0x10, -0x08, 0, 0x10 };
    for (size_t i = 0; i < 4; ++i) {
        safe[5] = mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, bad_disps[i]));
        TsoStackInfo sb = analyze_stack_frame(safe, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30);
        assert(sb.stack_private == 0 && sb.callee_save_private == 0);
    }

    /* 3. Indexed LEA [rbp + rax - 0x40]: rejected. */
    BbOp idx_agen = mk_agen(RBP, -0x40);
    idx_agen.index = RAX;
    idx_agen.scale = 1;
    safe[5] = mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), idx_agen);
    assert(analyze_stack_frame(safe, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30).callee_save_private == 0);

    /* 4. RSP escape: rejected. */
    TsoInsn rsp_esc[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x0c, M(MOV), 2, mk_reg(RDI, 8), mk_reg(RSP, 8)),
        mk_in(0x10, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x14, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(rsp_esc, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).callee_save_private == 0);

    /* 5. Mid-body push/pop: rejected for callee_save_private. */
    TsoInsn mid_push[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x14, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x18, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(mid_push, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20).callee_save_private == 0);

    /* 6. Frameless function with callee-saved pushes and LEA [rbp - 0x40] (rbp is NOT FP): accepted. */
    TsoInsn frameless[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x04, M(PUSH), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x14, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x18, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sf = analyze_stack_frame(frameless, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20);
    assert(sf.stack_private == 1 && sf.callee_save_private == 1 && sf.callee_save_fp == 0 && sf.pro_push_end == 2);

    /* 7. Live patch with LEA into saved-reg slot rejects callee_save_private; safe LEA keeps it. */
    safe[5] = mk_in(0x14, M(NOP), 0, none_op(), none_op());
    TsoInsn bad_pin[] = { mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x08)) };
    TsoPatchSpan bps = { bad_pin, 1, 5 };
    assert(analyze_stack_frame(safe, 12, NULL, 0, &bps, 1, 0, 0x00, 0x30).callee_save_private == 0);
    TsoInsn ok_pin[] = { mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)) };
    TsoPatchSpan ops = { ok_pin, 1, 5 };
    TsoStackInfo sop = analyze_stack_frame(safe, 12, NULL, 0, &ops, 1, 0, 0x00, 0x30);
    assert(sop.stack_private == 0 && sop.callee_save_private == 1);

    /* 8. Soundness: epilogue pops exceeding prologue callee-save pushes must NOT relax escaped locals. */
    TsoInsn pop_local[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x10, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x10)),
        mk_in(0x10, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x14, M(POP), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x18, M(POP), 1, mk_reg(RDX, 8), none_op()),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo spl = analyze_stack_frame(pop_local, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24);
    assert(spl.stack_private == 0 && spl.callee_save_private == 1 && spl.callee_saved_bytes == 0);
    assert(tso_is_callee_save_insn(spl, pop_local, 9, 0, NULL, 0, NULL, 0, 0x00, 0x24) == 1);
    assert(tso_is_callee_save_insn(spl, pop_local, 9, 5, NULL, 0, NULL, 0, 0x00, 0x24) == 0); /* pop rax */
    assert(tso_is_callee_save_insn(spl, pop_local, 9, 6, NULL, 0, NULL, 0, 0x00, 0x24) == 0); /* pop rdx */
    assert(tso_is_callee_save_insn(spl, pop_local, 9, 7, NULL, 0, NULL, 0, 0x00, 0x24) == 1); /* pop rbp */

    /* 9. Intervening ADD rsp between POP and POP RBP must reject the preceding POP. */
    TsoInsn pop_add_pop[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x0c, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x10, 4)),
        mk_in(0x10, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x18)),
        mk_in(0x14, M(POP), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x08, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x20, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo spap = analyze_stack_frame(pop_add_pop, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28);
    assert(spap.callee_save_private == 1 && spap.callee_saved_bytes == 8);
    assert(tso_is_callee_save_insn(spap, pop_add_pop, 10, 5, NULL, 0, NULL, 0, 0x00, 0x28) == 0); /* pop rax */
    assert(tso_is_callee_save_insn(spap, pop_add_pop, 10, 7, NULL, 0, NULL, 0, 0x00, 0x28) == 1); /* pop r15 */
    assert(tso_is_callee_save_insn(spap, pop_add_pop, 10, 8, NULL, 0, NULL, 0, 0x00, 0x28) == 1); /* pop rbp */
}

static uint8_t mock_callee_noescape(uint64_t target, void *ctx);

static void test_epilogue_indirect_tail(void) {
    /* 1. pop rbp; jmp rax */
    TsoInsn t1[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(JMP), 1, mk_reg(RAX, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t1, 4, 3, NULL, 0) == 1);
    TsoStackInfo s1 = analyze_stack_frame(t1, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10);
    assert(s1.stack_private == 1 && s1.fp_valid == 1 && s1.callee_save_private == 1);

    /* 2. leave; jmp r11 */
    TsoInsn t2[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x10, M(JMP), 1, mk_reg(R11, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t2, 5, 4, NULL, 0) == 1);
    TsoStackInfo s2 = analyze_stack_frame(t2, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14);
    assert(s2.stack_private == 1 && s2.fp_valid == 1 && s2.frame_depth == 0x28);

    /* 3. Negative: jmp rax without pop rbp/leave */
    TsoInsn t3[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(JMP), 1, mk_reg(RAX, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t3, 3, 2, NULL, 0) == 0);

    /* 4. Negative: branch target lands directly on jmp rax */
    uint64_t tgt[] = { 0x0c };
    assert(tso_is_epilogue_indirect_tail_at(t1, 4, 3, tgt, 1) == 0);

    /* 5. Negative: jmp rbp */
    TsoInsn t5[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(JMP), 1, mk_reg(RBP, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t5, 4, 3, NULL, 0) == 0);

    /* 6. Negative: jmp to register popped inside epilogue tail */
    TsoInsn t6[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(POP), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x10, M(JMP), 1, mk_reg(RAX, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t6, 5, 4, NULL, 0) == 0);

    /* 7. Negative: non-contiguous offset between pop rbp and jmp rax */
    TsoInsn t7[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(JMP), 1, mk_reg(RAX, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t7, 4, 3, NULL, 0) == 0);

    /* 8. Positive: pop rbx; pop rbp; jmp [rax+0x48] */
    TsoInsn t8[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x0c, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x10, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x14, M(JMP), 1, mk_mem(RAX, 0x48, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t8, 6, 5, NULL, 0) == 1);
    TsoStackInfo s8 = analyze_stack_frame(t8, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18);
    assert(s8.stack_private == 1 && s8.fp_valid == 1 && s8.callee_save_private == 1);

    /* 9. Positive: frameless add rsp, N; jmp [rax+0x28] */
    TsoInsn t9[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x28, 4)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, 8, 8), mk_reg(RDI, 8)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x28, 4)),
        mk_in(0x0c, M(JMP), 1, mk_mem(RAX, 0x28, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t9, 4, 3, NULL, 0) == 1);
    TsoStackInfo s9 = analyze_stack_frame(t9, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10);
    assert(s9.stack_private == 1 && s9.fp_valid == 0 && s9.frame_depth == 0x28);

    /* 10. Negative: indexed jump table jmp [rax+rcx*8] */
    BbOp idx_mem = mk_mem(RAX, 0, 8);
    idx_mem.index = RCX;
    idx_mem.scale = 8;
    TsoInsn t10[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(JMP), 1, idx_mem, none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t10, 4, 3, NULL, 0) == 0);

    /* 11. Negative: pop rax; jmp [rax+0x10] (base popped in epilogue) */
    TsoInsn t11[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x0c, M(POP), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x10, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x14, M(JMP), 1, mk_mem(RAX, 0x10, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t11, 6, 5, NULL, 0) == 0);

    /* 12. Negative: jmp [rsp+8] */
    TsoInsn t12[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(JMP), 1, mk_mem(RSP, 8, 8), none_op()),
    };
    assert(tso_is_epilogue_indirect_tail_at(t12, 4, 3, NULL, 0) == 0);

    /* 13. Negative: frameless add rsp doesn't restore full pro_depth */
    TsoInsn t13[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x08, M(JMP), 1, mk_mem(RAX, 0x28, 8), none_op()),
    };
    assert(analyze_stack_frame(t13, 3, NULL, 0, NULL, 0, 0, 0x00, 0x0c).stack_private == 0);

    /* 14. Negative: tainted base in jmp [rax+0x10] */
    TsoInsn t14[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -8)),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(JMP), 1, mk_mem(RAX, 0x10, 8), none_op()),
    };
    assert(analyze_stack_frame_ip(t14, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);
}

static void test_frameless_pop_rbp(void) {
    /* Frameless (-fomit-frame-pointer) function saving RBP as an ordinary callee-saved GPR. */
    TsoInsn fn[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x188, 4)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RSP, 0x20, 8), mk_reg(RAX, 8)),
        mk_in(0x10, M(MOV), 2, mk_reg(RBP, 8), mk_imm(0x106, 4)),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x188, 4)),
        mk_in(0x18, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(fn, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24);
    assert(s.stack_private == 1);
    assert(s.fp_valid == 0);
    assert(s.frame_depth == 0x198);
    assert(s.callee_save_private == 1 && s.callee_save_fp == 0 && s.callee_saved_bytes == 16);
    BbOp rsp_20 = mk_mem(RSP, 0x20, 8);
    BbOp rbp_m8 = mk_mem(RBP, -8, 8);
    assert(tso_op_is_priv_stack(s, &rsp_20) == 1);
    assert(tso_op_is_priv_stack(s, &rbp_m8) == 0);
    assert(tso_is_callee_save_insn(s, fn, 9, 0, NULL, 0, NULL, 0, 0x00, 0x24) == 1);
    assert(tso_is_callee_save_insn(s, fn, 9, 6, NULL, 0, NULL, 0, 0x00, 0x24) == 1);
    assert(tso_is_callee_save_insn(s, fn, 9, 7, NULL, 0, NULL, 0, 0x00, 0x24) == 1);

    /* Negative: frameless pop rbp; jmp rax must NOT be accepted as an epilogue tail (allow_rbp_ops=0). */
    TsoInsn bad_tail[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(JMP), 1, mk_reg(RAX, 8), none_op()),
    };
    assert(tso_is_epilogue_tail(bad_tail, 5, 2, NULL, 0, NULL, 0, 0x00, 0x14, 0) == 0);
    assert(analyze_stack_frame(bad_tail, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).frame_depth == 0);

    /* Positive: frameless pop rbp followed by an out-of-function jmp imm tail call. */
    TsoInsn jmp_tail[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(JMP), 1, mk_imm(0x2000, 8), none_op()),
    };
    assert(tso_is_epilogue_tail(jmp_tail, 5, 2, NULL, 0, NULL, 0, 0x00, 0x14, 0) == 1);
    assert(analyze_stack_frame(jmp_tail, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).frame_depth == 0x48);
}

static void test_avx_aligned_prologue_and_lea_epilogue(void) {
    /* 1. Real Bloodborne shape: push rbp; mov rbp, rsp; 2 callee-saved pushes (16B);
     *    and rsp, -32; sub rsp, 0xc0; ...; lea rsp, [rbp - 0x10]; pop r14; pop r15; pop rbp; ret. */
    TsoInsn avx[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x0c, M(PUSH), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x14, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0xc0, 4)),
        mk_in(0x18, M(MOV), 2, mk_mem(RSP, 0x20, 8), mk_reg(RAX, 8)),
        mk_in(0x1c, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)),
        mk_in(0x20, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x24, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x28, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x2c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(avx, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30);
    assert(s.stack_private == 1 && s.fp_valid == 1 && s.frame_depth == 0xc0);
    assert(s.callee_save_private == 1 && s.callee_save_fp == 1 && s.callee_saved_bytes == 16);
    BbOp rsp_0 = mk_mem(RSP, 0, 8);
    BbOp rsp_b8 = mk_mem(RSP, 0xb8, 8);
    BbOp rsp_c0 = mk_mem(RSP, 0xc0, 8);
    BbOp rsp_straddle = mk_mem(RSP, 0xbc, 8);
    BbOp rbp_m8 = mk_mem(RBP, -8, 8);
    assert(tso_op_is_priv_stack(s, &rsp_0) == 1);
    assert(tso_op_is_priv_stack(s, &rsp_b8) == 1);
    assert(tso_op_is_priv_stack(s, &rsp_c0) == 0);
    assert(tso_op_is_priv_stack(s, &rsp_straddle) == 0);
    assert(tso_op_is_priv_stack(s, &rbp_m8) == 1);

    /* 2. Boundary alignment masks: -16, -64, -4096 accepted with SUB. */
    const int64_t good_masks[] = { -16, -64, -4096 };
    for (size_t i = 0; i < 3; ++i) {
        avx[4] = mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(good_masks[i], 4));
        TsoStackInfo sg = analyze_stack_frame(avx, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30);
        assert(sg.stack_private == 1 && sg.fp_valid == 1 && sg.frame_depth == 0xc0);
    }
    avx[4] = mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1));

    /* 3. NOP between AND and SUB is allowed. */
    TsoInsn avx_nop[] = {
        avx[0], avx[1], avx[2], avx[3], avx[4],
        mk_in(0x14, M(NOP), 0, none_op(), none_op()),
        mk_in(0x18, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x1c, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)),
        mk_in(0x20, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x24, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x28, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x2c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sn = analyze_stack_frame(avx_nop, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30);
    assert(sn.stack_private == 1 && sn.fp_valid == 1 && sn.frame_depth == 0x40);

    /* 4. AND rsp, -16 without SUB => frame_depth == 0, [rbp-d] still relaxed. */
    TsoInsn no_sub[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(AND), 2, mk_reg(RSP, 8), mk_imm(-16, 1)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RBP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x10, M(MOV), 2, mk_reg(RSP, 8), mk_reg(RBP, 8)),
        mk_in(0x14, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sns = analyze_stack_frame(no_sub, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c);
    assert(sns.stack_private == 1 && sns.fp_valid == 1 && sns.frame_depth == 0);
    assert(tso_op_is_priv_stack(sns, &rbp_m8) == 1);
    assert(tso_op_is_priv_stack(sns, &rsp_0) == 0);

    /* 5. Frameless AND rsp, -32 + SUB => frame_depth == 0. */
    TsoInsn frameless_and[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x04, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x10, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(frameless_and, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18).frame_depth == 0);

    /* 6. Non-pow2 and out-of-range masks => frame_depth == 0. */
    const int64_t bad_masks[] = { -24, -48, -96, -8, -1, 0, 32, -8192 };
    for (size_t i = 0; i < sizeof(bad_masks) / sizeof(bad_masks[0]); ++i) {
        avx[4] = mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(bad_masks[i], 4));
        assert(analyze_stack_frame(avx, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30).frame_depth == 0);
    }
    avx[4] = mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1));

    /* 7. AND after SUB => frame_depth == 0. */
    TsoInsn and_after_sub[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x10, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(and_after_sub, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18).frame_depth == 0);

    /* 8. Second AND before SUB and after SUB => frame_depth == 0. */
    TsoInsn two_and_pre[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x0c, M(AND), 2, mk_reg(RSP, 8), mk_imm(-64, 1)),
        mk_in(0x10, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x14, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(two_and_pre, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).frame_depth == 0);

    TsoInsn two_and_post[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x0c, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(-64, 1)),
        mk_in(0x14, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(two_and_post, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).frame_depth == 0);

    /* 9. PUSH after AND before SUB => frame_depth == 0. */
    TsoInsn push_after_and[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x0c, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x10, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x14, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(push_after_and, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).frame_depth == 0);

    /* 10. Branch target inside prologue (on AND or on SUB after AND) => stops with frame_depth == 0. */
    uint64_t tgt_and[] = { 0x10 };
    uint64_t tgt_sub[] = { 0x14 };
    assert(analyze_stack_frame(avx, 12, tgt_and, 1, NULL, 0, 0, 0x00, 0x30).frame_depth == 0);
    assert(analyze_stack_frame(avx, 12, tgt_sub, 1, NULL, 0, 0, 0x00, 0x30).frame_depth == 0);

    /* 11. lea rsp, [rbp - wrong_disp], indexed, segment, or outside epilogue tail => rejected. */
    const int64_t bad_lea_disps[] = { -0x18, -0x08, 0, 0x10 };
    for (size_t i = 0; i < 4; ++i) {
        avx[7] = mk_in(0x1c, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, bad_lea_disps[i]));
        TsoStackInfo sb = analyze_stack_frame(avx, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30);
        assert(sb.stack_private == 0 && sb.callee_save_private == 0);
    }
    BbOp idx_lea = mk_agen(RBP, -0x10);
    idx_lea.index = RAX;
    idx_lea.scale = 1;
    avx[7] = mk_in(0x1c, M(LEA), 2, mk_reg(RSP, 8), idx_lea);
    assert(analyze_stack_frame(avx, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30).stack_private == 0);

    BbOp seg_lea = mk_agen(RBP, -0x10);
    seg_lea.segment = 1;
    avx[7] = mk_in(0x1c, M(LEA), 2, mk_reg(RSP, 8), seg_lea);
    assert(analyze_stack_frame(avx, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30).stack_private == 0);

    /* lea rsp, [rbp - 0x10] outside epilogue tail (followed by memory write) => rejected. */
    avx[7] = mk_in(0x1c, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10));
    TsoInsn lea_mid[] = {
        avx[0], avx[1], avx[2], avx[3], avx[4], avx[5],
        mk_in(0x18, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)),
        mk_in(0x1c, M(MOV), 2, mk_mem(RSP, 0, 8), mk_reg(RAX, 8)),
        avx[8], avx[9], avx[10], avx[11],
    };
    assert(analyze_stack_frame(lea_mid, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30).stack_private == 0);

    /* lea rsp, [rbp - 0x10] in live patch => rejected. */
    avx[6] = mk_in(0x18, M(NOP), 0, none_op(), none_op());
    TsoInsn pin_lea[] = { mk_in(0x18, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)) };
    TsoPatchSpan ps_lea = { pin_lea, 1, 6 };
    TsoStackInfo sp_lea = analyze_stack_frame(avx, 12, NULL, 0, &ps_lea, 1, 0, 0x00, 0x30);
    assert(sp_lea.stack_private == 0 && sp_lea.callee_save_private == 0);
    avx[6] = mk_in(0x18, M(MOV), 2, mk_mem(RSP, 0x20, 8), mk_reg(RAX, 8));

    /* lea rsp, [rbp - 0x10] after pop rbp => rejected. */
    TsoInsn lea_after_pop[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, 0)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(lea_after_pop, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);

    /* 12. lea rsp, [rbp - 0x10] + pop r14; pop r15; pop rbp; jmp rax => accepted. */
    TsoInsn avx_ind_tail[] = {
        avx[0], avx[1], avx[2], avx[3], avx[4], avx[5], avx[6], avx[7], avx[8], avx[9], avx[10],
        mk_in(0x2c, M(JMP), 1, mk_reg(RAX, 8), none_op()),
    };
    TsoStackInfo sit = analyze_stack_frame(avx_ind_tail, 12, NULL, 0, NULL, 0, 0, 0x00, 0x30);
    assert(sit.stack_private == 1 && sit.fp_valid == 1 && sit.frame_depth == 0xc0);

    /* 13. lea rsp, [rbp + 0] with 0 callee-saved pushes => accepted. */
    TsoInsn avx_zero_cs[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x0c, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x10, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, 0)),
        mk_in(0x14, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo szcs = analyze_stack_frame(avx_zero_cs, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c);
    assert(szcs.stack_private == 1 && szcs.fp_valid == 1 && szcs.frame_depth == 0x40);

    /* 14. AVX-aligned function with escaping LEA [rbp - 0x40] passed to CALL still gets callee_save_private! */
    TsoInsn avx_cs[] = {
        avx[0], avx[1], avx[2], avx[3], avx[4], avx[5],
        mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)),
        mk_in(0x1c, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x20, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)),
        mk_in(0x24, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x28, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x2c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x30, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo scs = analyze_stack_frame(avx_cs, 13, NULL, 0, NULL, 0, 0, 0x00, 0x34);
    assert(scs.stack_private == 0 && scs.callee_save_private == 1 && scs.callee_saved_bytes == 16);
    assert(tso_is_callee_save_insn(scs, avx_cs, 13, 0, NULL, 0, NULL, 0, 0x00, 0x34) == 1);
    assert(tso_is_callee_save_insn(scs, avx_cs, 13, 2, NULL, 0, NULL, 0, 0x00, 0x34) == 1);
    assert(tso_is_callee_save_insn(scs, avx_cs, 13, 9, NULL, 0, NULL, 0, 0x00, 0x34) == 1);
    assert(tso_is_callee_save_insn(scs, avx_cs, 13, 10, NULL, 0, NULL, 0, 0x00, 0x34) == 1);
    assert(tso_is_callee_save_insn(scs, avx_cs, 13, 11, NULL, 0, NULL, 0, 0x00, 0x34) == 1);
    assert(tso_is_callee_save_insn(scs, avx_cs, 13, 8, NULL, 0, NULL, 0, 0x00, 0x34) == 0); /* lea rsp */

    /* 15. Negative: branch-target NOP after pop rbp must NOT re-enable lea rsp / mov rsp, rbp. */
    uint64_t nop_tgt[] = {0x0c};
    TsoInsn nop_lea[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(NOP), 0, none_op(), none_op()),
        mk_in(0x10, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, 0)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(nop_lea, 6, nop_tgt, 1, NULL, 0, 0, 0x00, 0x18).stack_private == 0);

    TsoInsn nop_mov[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(NOP), 0, none_op(), none_op()),
        mk_in(0x10, M(MOV), 2, mk_reg(RSP, 8), mk_reg(RBP, 8)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(nop_mov, 6, nop_tgt, 1, NULL, 0, 0, 0x00, 0x18).stack_private == 0);

    /* 16. Negative: pop rbp; leave; ret must NOT be accepted. */
    TsoInsn pop_leave[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(LEAVE), 0, none_op(), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(pop_leave, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);
}

static void test_leaf_non_escaping_lea(void) {
    /* 1. Positive: leaf with LEA [rbp - 0x20] dereferenced (not stored as value, not returned). */
    TsoInsn leaf_pos[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_mem(RAX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x14, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RAX, 0, 8)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sp = analyze_stack_frame(leaf_pos, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24);
    assert(sp.stack_private == 1 && sp.leaf_lea_private == 1 && sp.fp_valid == 1 && sp.frame_depth == 0x28);
    assert(sp.is_leaf == 1);

    /* 2. Positive: leaf with LEA [rsp + 0x08] dereferenced and overwritten before return. */
    TsoInsn leaf_rsp[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RCX, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(MOV), 2, mk_mem(RCX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x0c, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RCX, 0, 8)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sr = analyze_stack_frame(leaf_rsp, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18);
    assert(sr.stack_private == 1 && sr.leaf_lea_private == 1 && sr.frame_depth == 0x20);

    /* 3. Negative: leaf storing stack-derived address to memory (as value operand). */
    TsoInsn esc_store[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_mem(RDI, 0, 8), mk_reg(RAX, 8)),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x18, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(esc_store, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20).stack_private == 0);

    /* 4. Negative: leaf returning stack-derived address in RAX or RDX. */
    TsoInsn esc_ret_rax[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(esc_ret_rax, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10).stack_private == 0);
    esc_ret_rax[1] = mk_in(0x04, M(LEA), 2, mk_reg(RDX, 8), mk_agen(RSP, 0x08));
    assert(analyze_stack_frame(esc_ret_rax, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10).stack_private == 0);

    /* 5. Negative: taint propagated via copy + LEA offset then stored to memory. */
    TsoInsn esc_chain[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RCX, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(MOV), 2, mk_reg(R8, 8), mk_reg(RCX, 8)),
        mk_in(0x0c, M(LEA), 2, mk_reg(R9, 8), mk_agen(R8, 4)),
        mk_in(0x10, M(MOV), 2, mk_mem(RDI, 0, 8), mk_reg(R9, 8)),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(esc_chain, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).stack_private == 0);

    /* 6. Positive: non-escaping LEA with caller-confirmed no_return call (e.g. __stack_chk_fail). */
    TsoInsn leaf_noret[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RCX, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(MOV), 2, mk_mem(RCX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x0c, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    uint8_t noret[6] = {0, 0, 0, 1, 0, 0};
    TsoStackInfo snr = analyze_stack_frame_ex(leaf_noret, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18, noret, 0);
    assert(snr.stack_private == 1 && snr.leaf_lea_private == 1 && snr.is_leaf == 0);
    /* Same with has_interp == 1: leaf relaxation disabled. */
    TsoStackInfo sni = analyze_stack_frame_ex(leaf_noret, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18, noret, 1);
    assert(sni.stack_private == 0 && sni.leaf_lea_private == 0 && sni.is_leaf == 0);
}

static void test_avx_aligned_callee_save_with_rsp_lea(void) {
    /* 1. Positive: AVX-aligned FP frame with LEA rdi, [rsp + 0x10] (0 <= 0x10 < 0xc0) keeps callee_save_private. */
    TsoInsn avx_rsp[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x0c, M(PUSH), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x14, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0xc0, 4)),
        mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0x10)),
        mk_in(0x1c, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x20, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)),
        mk_in(0x24, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x28, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x2c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x30, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo ok = analyze_stack_frame(avx_rsp, 13, NULL, 0, NULL, 0, 0, 0x00, 0x34);
    assert(ok.stack_private == 0 && ok.callee_save_private == 1 && ok.callee_saved_bytes == 16);
    /* Boundary: disp == 0 and disp == 0xbf accepted. */
    avx_rsp[6] = mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0));
    assert(analyze_stack_frame(avx_rsp, 13, NULL, 0, NULL, 0, 0, 0x00, 0x34).callee_save_private == 1);
    avx_rsp[6] = mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0xbf));
    assert(analyze_stack_frame(avx_rsp, 13, NULL, 0, NULL, 0, 0, 0x00, 0x34).callee_save_private == 1);

    /* 2. Negative: disp == pro_depth (0xc0), disp > pro_depth (0xc8), disp < 0 (-8), indexed [rsp+rax+0x10]. */
    const int64_t bad[] = { 0xc0, 0xc8, -8 };
    for (size_t i = 0; i < 3; ++i) {
        avx_rsp[6] = mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, bad[i]));
        assert(analyze_stack_frame(avx_rsp, 13, NULL, 0, NULL, 0, 0, 0x00, 0x34).callee_save_private == 0);
    }
    BbOp idx = mk_agen(RSP, 0x10);
    idx.index = RAX;
    idx.scale = 1;
    avx_rsp[6] = mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), idx);
    assert(analyze_stack_frame(avx_rsp, 13, NULL, 0, NULL, 0, 0, 0x00, 0x34).callee_save_private == 0);

    /* 3. Negative: mid-body SUB rsp invalidates frame_depth_ok -> rejects callee_save_private when [rsp+K] LEA used. */
    TsoInsn avx_mod[] = {
        avx_rsp[0], avx_rsp[1], avx_rsp[2], avx_rsp[3], avx_rsp[4], avx_rsp[5],
        mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0x10)),
        mk_in(0x1c, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x10, 4)),
        mk_in(0x20, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)),
        mk_in(0x24, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x28, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x2c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x30, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(avx_mod, 13, NULL, 0, NULL, 0, 0, 0x00, 0x34).callee_save_private == 0);
}

static void test_red_zone_leaf(void) {
    /* 1. Positive: frameless pure leaf accessing Red Zone [-128 .. 0). */
    TsoInsn rz[] = {
        mk_in(0x00, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RDI, 8)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, -128, 8), mk_reg(RSI, 8)),
        mk_in(0x08, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RSP, -8, 8)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(rz, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10);
    assert(s.stack_private == 1 && s.is_leaf == 1 && s.frame_depth == 0);
    BbOp rz_m8 = mk_mem(RSP, -8, 8);
    BbOp rz_m128 = mk_mem(RSP, -128, 8);
    BbOp rz_m1 = mk_mem(RSP, -1, 1);
    BbOp rz_oob_132 = mk_mem(RSP, -132, 4);
    BbOp rz_oob_129 = mk_mem(RSP, -129, 1);
    BbOp rz_straddle = mk_mem(RSP, -4, 8);
    BbOp rz_zero = mk_mem(RSP, 0, 8);
    assert(tso_op_is_priv_stack(s, &rz_m8) == 1);
    assert(tso_op_is_priv_stack(s, &rz_m128) == 1);
    assert(tso_op_is_priv_stack(s, &rz_m1) == 1);
    assert(tso_op_is_priv_stack(s, &rz_oob_132) == 0);
    assert(tso_op_is_priv_stack(s, &rz_oob_129) == 0);
    assert(tso_op_is_priv_stack(s, &rz_straddle) == 0);
    assert(tso_op_is_priv_stack(s, &rz_zero) == 0);

    /* 2. Negative: non-leaf with CALL. */
    TsoInsn non_leaf[] = {
        mk_in(0x00, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RDI, 8)),
        mk_in(0x04, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x08, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo snl = analyze_stack_frame(non_leaf, 3, NULL, 0, NULL, 0, 0, 0x00, 0x0c);
    assert(snl.is_leaf == 0 && tso_op_is_priv_stack(snl, &rz_m8) == 0);

    /* 3. Negative: leaf with body PUSH/POP (after prologue SUB rsp). */
    TsoInsn body_push[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x10, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x14, M(MOV), 2, mk_mem(RBP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sbp = analyze_stack_frame(body_push, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24);
    assert(sbp.stack_private == 1 && sbp.is_leaf == 0 && tso_op_is_priv_stack(sbp, &rz_m8) == 0);

    /* 4. Negative: tail-call with rsp != entry_rsp. */
    TsoInsn bad_tail[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x10, 4)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RDI, 8)),
        mk_in(0x08, M(JMP), 1, mk_imm(0x1000, 4), none_op()),
    };
    TsoStackInfo sbt = analyze_stack_frame(bad_tail, 3, NULL, 0, NULL, 0, 0, 0x00, 0x0c);
    assert(sbt.is_leaf == 0 && tso_op_is_priv_stack(sbt, &rz_m8) == 0);

    /* 5. Positive: tail-call with rsp == entry_rsp (frameless JMP). */
    TsoInsn good_tail[] = {
        mk_in(0x00, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RDI, 8)),
        mk_in(0x04, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RSP, -8, 8)),
        mk_in(0x08, M(JMP), 1, mk_imm(0x1000, 4), none_op()),
    };
    TsoStackInfo sgt = analyze_stack_frame(good_tail, 3, NULL, 0, NULL, 0, 0, 0x00, 0x0c);
    assert(sgt.stack_private == 1 && sgt.is_leaf == 1 && tso_op_is_priv_stack(sgt, &rz_m8) == 1);
}

static void test_partial_xchg_xadd_cmpxchg_taint(void) {
    /* 1. Partial-width XCHG al, bl must preserve taint on RAX (upper bits unchanged) and taint RBX. */
    TsoInsn xchg8[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, -8)),
        mk_in(0x04, M(XCHG), 2, mk_reg(RAX, 1), mk_reg(RBX, 1)),
        mk_in(0x08, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(xchg8, 3, NULL, 0, NULL, 0, 0, 0x00, 0x0c).stack_private == 0);

    /* 2. Full-width 64-bit XCHG rax, rbx swaps taint cleanly: RAX becomes untainted. */
    TsoInsn xchg64[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, -8)),
        mk_in(0x04, M(MOV), 2, mk_reg(RBX, 8), mk_imm(0, 4)),
        mk_in(0x08, M(XCHG), 2, mk_reg(RAX, 8), mk_reg(RBX, 8)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(xchg64, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10).stack_private == 1);

    /* 3. XADD rdi, rax propagates taint from rdi into rax (returned). */
    TsoInsn xadd_fn[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, -8)),
        mk_in(0x04, M(MOV), 2, mk_reg(RAX, 8), mk_imm(0, 4)),
        mk_in(0x08, M(XADD), 2, mk_reg(RDI, 8), mk_reg(RAX, 8)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(xadd_fn, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10).stack_private == 0);

    /* 4. CMPXCHG rdi, rsi propagates taint from rdi into RAX (returned on mismatch). */
    TsoInsn cmpxchg_fn[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, -8)),
        mk_in(0x04, M(MOV), 2, mk_reg(RAX, 8), mk_imm(0, 4)),
        mk_in(0x08, M(MOV), 2, mk_reg(RSI, 8), mk_imm(0, 4)),
        mk_in(0x0c, M(CMPXCHG), 2, mk_reg(RDI, 8), mk_reg(RSI, 8)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(cmpxchg_fn, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);
}

static uint8_t mock_callee_noescape(uint64_t target, void *ctx) {
    (void)ctx;
    if (target == 0x200) return 0x01u;                         /* arg0 (rdi) non-escaping */
    if (target == 0x300) return 0x07u | TSO_CALLEE_RET_ARG0;   /* memcpy/memmove model */
    if (target == 0x400) return 0x05u | TSO_CALLEE_RET_ARG0;   /* memset model (rsi escapes as byte value) */
    return 0x00u;                                              /* unknown/escaping callee */
}

static void test_interprocedural_non_escaping(void) {
    /* 1. Positive: LEA [rbp - 0x20] passed in RDI to callee 0x200 (param 0 non-escaping). */
    TsoInsn call_safe[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(CALL), 1, mk_imm(0x1f0, 4), none_op()), /* 0x10 + 0x1f0 = 0x200 */
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x18, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s1 = analyze_stack_frame_ip(call_safe, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                             NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0);
    assert(s1.stack_private == 1 && s1.leaf_lea_private == 1 && s1.is_leaf == 0 && s1.fp_valid == 1);

    /* 2. Negative: LEA [rbp - 0x20] passed in RSI (param 1) to callee 0x200 (only param 0 non-escaping). */
    call_safe[3] = mk_in(0x0c, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RBP, -0x20));
    TsoStackInfo s2 = analyze_stack_frame_ip(call_safe, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                             NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0);
    assert(s2.stack_private == 0 && s2.leaf_lea_private == 0);

    /* 3. Negative: LEA [rbp - 0x20] passed in RDI to unknown callee 0x900. */
    call_safe[3] = mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20));
    call_safe[4] = mk_in(0x10, M(CALL), 1, mk_imm(0x8f0, 4), none_op()); /* 0x900 */
    TsoStackInfo s3 = analyze_stack_frame_ip(call_safe, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                             NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0);
    assert(s3.stack_private == 0);

    /* 4. Negative: memcpy-like call (TSO_CALLEE_RET_ARG0) with tainted RDI taints RAX; returning RAX escapes. */
    TsoInsn memcpy_ret[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(CALL), 1, mk_imm(0x2f0, 4), none_op()), /* 0x300 */
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x18, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame_ip(memcpy_ret, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 5. Positive: memcpy-like call with tainted RSI (not RDI) keeps RAX untainted even when returned. */
    memcpy_ret[3] = mk_in(0x0c, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RBP, -0x20));
    TsoStackInfo s5 = analyze_stack_frame_ip(memcpy_ret, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                             NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0);
    assert(s5.stack_private == 1 && s5.leaf_lea_private == 1);

    /* 6. Positive: memcpy-like call with tainted RDI followed by overwriting RAX before RET. */
    TsoInsn memcpy_clobber[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(CALL), 1, mk_imm(0x2f0, 4), none_op()), /* 0x300 */
        mk_in(0x14, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame_ip(memcpy_clobber, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 1);

    /* 7. Negative: memset-like call (0x05) rejects tainted RSI (fill byte). */
    TsoInsn memset_rsi[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(CALL), 1, mk_imm(0x3f8, 4), none_op()), /* 0x400 */
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame_ip(memset_rsi, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 8. Positive vs negative init_taint summary check for param 0 (RDI). */
    TsoInsn sum_safe[] = {
        mk_in(0x00, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RDI, 0, 8)),
        mk_in(0x04, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_taint_non_escaping(sum_safe, 2, 0, 0, 0, 0x00, 0x08, NULL, NULL,
                                  (uint16_t)(1u << RDI), mock_callee_noescape, NULL,
                                  0, NULL, 0, 0, 0, 0) == 1);
    TsoInsn sum_esc_ret[] = {
        mk_in(0x00, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RDI, 8)),
        mk_in(0x04, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_taint_non_escaping(sum_esc_ret, 2, 0, 0, 0, 0x00, 0x08, NULL, NULL,
                                  (uint16_t)(1u << RDI), mock_callee_noescape, NULL,
                                  0, NULL, 0, 0, 0, 0) == 0);
    TsoInsn sum_esc_store[] = {
        mk_in(0x00, M(MOV), 2, mk_mem(RSI, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x04, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_taint_non_escaping(sum_esc_store, 2, 0, 0, 0, 0x00, 0x08, NULL, NULL,
                                  (uint16_t)(1u << RDI), mock_callee_noescape, NULL,
                                  0, NULL, 0, 0, 0, 0) == 0);
}

static void test_cmpxchg16b_and_mulx_taint(void) {
    /* 1. CMPXCHG16B escapes when any of RAX/RBX/RCX/RDX is tainted. */
    const int regs4[4] = {RAX, RBX, RCX, RDX};
    for (int i = 0; i < 4; ++i) {
        TsoInsn cmpx[] = {
            mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
            mk_in(0x04, M(LEA), 2, mk_reg(regs4[i], 8), mk_agen(RSP, 0x08)),
            mk_in(0x08, M(CMPXCHG16B), 1, mk_mem(RDI, 0, 16), none_op()),
            mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
            mk_in(0x10, M(RET), 0, none_op(), none_op()),
        };
        assert(analyze_stack_frame(cmpx, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);
    }

    /* 2. CMPXCHG16B with untainted RAX/RBX/RCX/RDX stays private. */
    TsoInsn cmpx_ok[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(R8, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(CMPXCHG16B), 1, mk_mem(RDI, 0, 16), none_op()),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(cmpx_ok, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 1);

    /* 3. MULX propagates taint from RDX to BOTH op[0] (hi) and op[1] (lo). */
    TsoInsn mulx_rdx_hi = mk_in(0x08, M(MULX), 2, mk_reg(R8, 8), mk_reg(R9, 8));
    mulx_rdx_hi.in.count = 3;
    mulx_rdx_hi.in.op[2] = mk_reg(RSI, 8);
    TsoInsn mulx_rdx_esc[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RDX, 8), mk_agen(RSP, 0x08)),
        mulx_rdx_hi,
        mk_in(0x0c, M(MOV), 2, mk_mem(RDI, 0, 8), mk_reg(R9, 8)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(mulx_rdx_esc, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18).stack_private == 0);

    /* 4. MULX propagates taint from op[2] to op[1] (and op[0]). */
    TsoInsn mulx_op2_esc[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RSP, 0x08)),
        mulx_rdx_hi,
        mk_in(0x0c, M(MOV), 2, mk_mem(RDI, 0, 8), mk_reg(R8, 8)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(mulx_op2_esc, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18).stack_private == 0);

    /* 5. Untainted 64-bit MULX clears prior taint in both op[0] and op[1]. */
    TsoInsn mulx_clear_in = mk_in(0x0c, M(MULX), 2, mk_reg(R8, 8), mk_reg(R9, 8));
    mulx_clear_in.in.count = 3;
    mulx_clear_in.in.op[2] = mk_reg(RCX, 8);
    TsoInsn mulx_clear[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(R8, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(LEA), 2, mk_reg(R9, 8), mk_agen(RSP, 0x08)),
        mulx_clear_in,
        mk_in(0x10, M(MOV), 2, mk_mem(RDI, 0, 8), mk_reg(R8, 8)),
        mk_in(0x14, M(MOV), 2, mk_mem(RDI, 8, 8), mk_reg(R9, 8)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(mulx_clear, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20).stack_private == 1);
}

static void test_clean_indirect_call_taint(void) {
    /* 1. Positive: indirect call with tainted RBX (callee-saved, not arg/RAX/R10) only dereferenced. */
    TsoInsn ok[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RBX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(CALL), 1, mk_reg(RAX, 8), none_op()),
        mk_in(0x14, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RBX, 0, 8)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame_ip(ok, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24,
                                            NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0);
    assert(s.stack_private == 1 && s.leaf_lea_private == 1);

    /* 2. Negative: indirect call with tainted RBX that later escapes via return. */
    TsoInsn esc_after[] = {
        ok[0], ok[1], ok[2], ok[3], ok[4],
        mk_in(0x14, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RBX, 8)),
        ok[6], ok[7], ok[8],
    };
    assert(analyze_stack_frame_ip(esc_after, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 3. Negative: indirect call with taint in any of RDI/RSI/RDX/RCX/R8/R9/RAX/R10. */
    const int bad_regs[8] = { RDI, RSI, RDX, RCX, R8, R9, RAX, R10 };
    for (int i = 0; i < 8; ++i) {
        TsoInsn bad[] = {
            mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
            mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
            mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
            mk_in(0x0c, M(LEA), 2, mk_reg(bad_regs[i], 8), mk_agen(RBP, -0x20)),
            mk_in(0x10, M(CALL), 1, mk_reg(R11, 8), none_op()),
            mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
            mk_in(0x18, M(POP), 1, mk_reg(RBP, 8), none_op()),
            mk_in(0x1c, M(RET), 0, none_op(), none_op()),
        };
        assert(analyze_stack_frame_ip(bad, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                      NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);
    }

    /* 4. Negative: strict leaf mode (callee_noescape == NULL) still rejects indirect call. */
    assert(analyze_stack_frame_ip(ok, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24,
                                  NULL, 0, NULL, NULL, NULL, 0, 0).stack_private == 0);
}

static void test_jump_table_taint(void) {
    TsoInsn jt_ok[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RBX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(JMP), 1, mk_reg(RCX, 8), none_op()),
        mk_in(0x14, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RBX, 0, 8)),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
        mk_in(0x24, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x28, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x2c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x30, M(RET), 0, none_op(), none_op()),
    };
    const uint64_t jtt[] = { 0x14, 0x24 };
    /* 1. Positive: verified jump table targets don't escape tainted RBX. */
    TsoStackInfo s1 = analyze_stack_frame_ip(jt_ok, 13, jtt, 2, NULL, 0, 0, 0x00, 0x34,
                                             NULL, 0, NULL, NULL, jtt, 2, 1);
    assert(s1.stack_private == 1 && s1.leaf_lea_private == 1);

    /* 2. Negative: unverified jump table (all_jt_bounds_verified == 0). */
    assert(analyze_stack_frame_ip(jt_ok, 13, jtt, 2, NULL, 0, 0, 0x00, 0x34,
                                  NULL, 0, NULL, NULL, jtt, 2, 0).stack_private == 0);

    /* 3. Negative: verified jump table where one arm returns tainted RBX. */
    jt_ok[9] = mk_in(0x24, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RBX, 8));
    assert(analyze_stack_frame_ip(jt_ok, 13, jtt, 2, NULL, 0, 0, 0x00, 0x34,
                                  NULL, 0, NULL, NULL, jtt, 2, 1).stack_private == 0);
}

static void test_string_ops_taint(void) {
    /* 1. Positive: REP STOSQ with tainted RDI (stack buffer) and untainted RAX/RCX. */
    TsoInsn stos_ok[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x0c, M(MOV), 2, mk_reg(RCX, 8), mk_imm(4, 4)),
        mk_in(0x10, M(STOSQ), 0, none_op(), none_op()),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    stos_ok[4].in.rep = 1;
    TsoStackInfo s1 = analyze_stack_frame(stos_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c);
    assert(s1.stack_private == 1 && s1.leaf_lea_private == 1);

    /* 2. Negative: STOSQ with tainted RAX escapes stack address into memory. */
    TsoInsn stos_bad[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(STOSQ), 0, none_op(), none_op()),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(stos_bad, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);

    /* 3. Negative: REP STOSQ keeps RDI taint; returning RDI fails. */
    TsoInsn stos_ret_rdi[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(STOSQ), 0, none_op(), none_op()),
        mk_in(0x0c, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RDI, 8)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    stos_ret_rdi[2].in.rep = 1;
    assert(analyze_stack_frame(stos_ret_rdi, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18).stack_private == 0);

    /* 4. Positive: REP MOVSB keeps RSI/RDI taint, clears RCX (so returning RCX is safe). */
    TsoInsn movs_ok[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(LEA), 2, mk_reg(RCX, 8), mk_agen(RSP, 0x10)),
        mk_in(0x0c, M(MOVSB), 0, none_op(), none_op()),
        mk_in(0x10, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RCX, 8)),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    movs_ok[3].in.rep = 1;
    assert(analyze_stack_frame(movs_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).stack_private == 1);

    /* 5. Positive: LODSD (size 4) clears tainted RAX; Negative: LODSB (size 1) keeps tainted RAX. */
    TsoInsn lods[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(LODSD), 0, none_op(), none_op()),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(lods, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 1);
    lods[2] = mk_in(0x08, M(LODSB), 0, none_op(), none_op());
    assert(analyze_stack_frame(lods, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14).stack_private == 0);

    /* 6. Negative: REPE SCASB keeps tainted RCX (can stop early). */
    TsoInsn scas_rcx[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RCX, 8), mk_agen(RSP, 0x08)),
        mk_in(0x08, M(SCASB), 0, none_op(), none_op()),
        mk_in(0x0c, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RCX, 8)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    scas_rcx[2].in.rep = 1;
    assert(analyze_stack_frame(scas_rcx, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18).stack_private == 0);

    /* 7. Negative: string op still disqualifies callee_save_private when !stack_private. */
    TsoInsn cs_bad[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x0c, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RBP, 8)), /* hard escape -> !stack_private */
        mk_in(0x10, M(STOSQ), 0, none_op(), none_op()),
        mk_in(0x14, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x18, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo scs = analyze_stack_frame(cs_bad, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20);
    assert(scs.stack_private == 0 && scs.callee_save_private == 0);
}

static void test_tail_call_taint(void) {
    /* 1. Positive: direct out-of-function tail call to 0x200 with tainted RDI (arg0 non-escaping). */
    TsoInsn dtail_ok[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x14, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x18, M(JMP), 1, mk_imm(0x1e8, 4), none_op()), /* 0x200 */
    };
    assert(analyze_stack_frame_ip(dtail_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 1);

    /* 2. Negative: direct tail call to 0x300 (TSO_CALLEE_RET_ARG0) with tainted RDI. */
    dtail_ok[6] = mk_in(0x18, M(JMP), 1, mk_imm(0x2e8, 4), none_op()); /* 0x300 */
    assert(analyze_stack_frame_ip(dtail_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 3. Positive: direct tail call to 0x300 with tainted RSI (arg1 non-escaping, not returned). */
    dtail_ok[3] = mk_in(0x0c, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RBP, -0x20));
    assert(analyze_stack_frame_ip(dtail_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 1);

    /* 4. Negative: direct tail call to 0x200 with tainted RSI (not in 0x01 mask). */
    dtail_ok[6] = mk_in(0x18, M(JMP), 1, mk_imm(0x1e8, 4), none_op()); /* 0x200 */
    assert(analyze_stack_frame_ip(dtail_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 5. Positive: epilogue indirect tail call (`pop rbp; jmp r11`) with untainted args/RAX/R10. */
    TsoInsn itail[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RBX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_reg(RBX, 8), mk_mem(RBX, 0, 8)),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x18, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x1c, M(JMP), 1, mk_reg(R11, 8), none_op()),
    };
    assert(analyze_stack_frame_ip(itail, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 1);

    /* 6. Negative: epilogue indirect tail call with tainted RDI. */
    itail[3] = mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20));
    itail[4] = mk_in(0x10, M(NOP), 0, none_op(), none_op());
    assert(analyze_stack_frame_ip(itail, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);
}

static void test_private_stack_spill_taint(void) {
    /* 1. Positive: spill tainted ptr to [rbp - 0x10], reload into RCX, dereference only. */
    TsoInsn spill_ok[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x14, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RBP, -0x10, 8)),
        mk_in(0x18, M(MOV), 2, mk_mem(RCX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x1c, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x20, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x24, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x28, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s1 = analyze_stack_frame(spill_ok, 11, NULL, 0, NULL, 0, 0, 0x00, 0x2c);
    assert(s1.stack_private == 1 && s1.leaf_lea_private == 1);

    /* 2. Negative: reload spilled tainted ptr and return it in RAX. */
    spill_ok[7] = mk_in(0x1c, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RCX, 8));
    assert(analyze_stack_frame(spill_ok, 11, NULL, 0, NULL, 0, 0, 0x00, 0x2c).stack_private == 0);

    /* 3. Negative: reload spilled tainted ptr and store it to heap [rsi]. */
    spill_ok[6] = mk_in(0x18, M(MOV), 2, mk_mem(RSI, 0, 8), mk_reg(RCX, 8));
    spill_ok[7] = mk_in(0x1c, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4));
    assert(analyze_stack_frame(spill_ok, 11, NULL, 0, NULL, 0, 0, 0x00, 0x2c).stack_private == 0);

    /* 4. Positive: exact 8B untainted overwrite clears tainted spill slot. */
    TsoInsn spill_clear[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x14, M(MOV), 2, mk_mem(RBP, -0x10, 8), mk_reg(RDI, 8)),
        mk_in(0x18, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RBP, -0x10, 8)),
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x20, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(spill_clear, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28).stack_private == 1);

    /* 5. Negative: 4B overlapping read from tainted spill slot taints dest. */
    spill_clear[5] = mk_in(0x14, M(NOP), 0, none_op(), none_op());
    spill_clear[6] = mk_in(0x18, M(MOV), 2, mk_reg(RAX, 4), mk_mem(RBP, -0x0c, 4));
    assert(analyze_stack_frame(spill_clear, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28).stack_private == 0);

    /* 6. Negative: [rsp + 0x70] write overlaps tainted [rbp - 0x10] (frame_bottom == 0x80). */
    TsoInsn rsp_overlap[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x14, M(MOV), 2, mk_mem(RSP, 0x70, 8), mk_reg(RDI, 8)),
        mk_in(0x18, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x20, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(rsp_overlap, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28).stack_private == 0);

    /* 7. Negative: frame_depth_ok == 0 (mid-body push/pop) rejects spill taint tracking. */
    TsoInsn bad_depth[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x10, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x14, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x18, M(MOV), 2, mk_mem(RBP, -0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x1c, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x20, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x24, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x28, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(bad_depth, 11, NULL, 0, NULL, 0, 0, 0x00, 0x2c).stack_private == 0);

    /* 8. Negative: ANY tainted spill slot live across a returning CALL is rejected (prevents
     *    indirect escape through param_noescape callees like memcpy or 9+ stack args). */
    TsoInsn call_spill[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x14, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x18, M(CALL), 1, mk_imm(0x1e8, 4), none_op()), /* 0x200 */
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x20, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame_ip(call_spill, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);
    call_spill[4] = mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x50, 8), mk_reg(RAX, 8));
    assert(analyze_stack_frame_ip(call_spill, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 9. Negative: PUSH [rbp-0x10] reading a tainted spill slot is rejected. */
    TsoInsn push_spill[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x14, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x18, M(PUSH), 1, mk_mem(RBP, -0x10, 8), none_op()),
        mk_in(0x1c, M(POP), 1, mk_reg(RCX, 8), none_op()),
        mk_in(0x20, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x24, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x28, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(push_spill, 11, NULL, 0, NULL, 0, 0, 0x00, 0x2c).stack_private == 0);

    /* 10. Negative: direct tail call with tainted RAX rejected even when init_taint == 0. */
    TsoInsn tail_rax[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x14, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x18, M(JMP), 1, mk_imm(0x2e8, 4), none_op()), /* 0x300 */
    };
    assert(analyze_stack_frame_ip(tail_rax, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 11. Negative: REP LODSD with tainted RAX keeps RAX tainted (RCX may be 0). */
    TsoInsn rep_lods[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x20)),
        mk_in(0x10, M(LODSD), 0, none_op(), none_op()),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x18, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    rep_lods[4].in.rep = 1;
    assert(analyze_stack_frame(rep_lods, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20).stack_private == 0);
}

static void test_large_func_over_4096(void) {
    const size_t n = 4500;
    TsoInsn *fn = (TsoInsn *)calloc(n, sizeof(*fn));
    assert(fn != NULL);
    fn[0] = mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op());
    fn[1] = mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8));
    fn[2] = mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4));
    fn[3] = mk_in(0x0c, M(LEA), 2, mk_reg(RBX, 8), mk_agen(RBP, -0x20));
    for (size_t i = 4; i < n - 3; ++i)
        fn[i] = mk_in((uint64_t)(i * 4), M(NOP), 0, none_op(), none_op());
    fn[n - 3] = mk_in((uint64_t)((n - 3) * 4), M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4));
    fn[n - 2] = mk_in((uint64_t)((n - 2) * 4), M(POP), 1, mk_reg(RBP, 8), none_op());
    fn[n - 1] = mk_in((uint64_t)((n - 1) * 4), M(RET), 0, none_op(), none_op());

    /* 1. Positive: 4500-insn function with non-escaping LEA succeeds via heap-allocated taint buffers. */
    TsoStackInfo s = analyze_stack_frame(fn, n, NULL, 0, NULL, 0, 0, 0x00, (uint64_t)(n * 4));
    assert(s.stack_private == 1 && s.leaf_lea_private == 1);

    /* 2. Negative: same 4500-insn function returning tainted RBX at the end is caught. */
    fn[n - 4] = mk_in((uint64_t)((n - 4) * 4), M(MOV), 2, mk_reg(RAX, 8), mk_reg(RBX, 8));
    assert(analyze_stack_frame(fn, n, NULL, 0, NULL, 0, 0, 0x00, (uint64_t)(n * 4)).stack_private == 0);

    free(fn);
}

static void test_frameless_and_redzone_spill_taint(void) {
    /* 1. Positive: frameless fixed-frame spill to [rsp + 0x10], reload into RCX, dereference only. */
    TsoInsn fr_ok[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x04, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x08, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, 0x20)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RSP, 0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x10, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RSP, 0x10, 8)),
        mk_in(0x14, M(MOV), 2, mk_mem(RCX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x18, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x20, M(POP), 1, mk_reg(RBX, 8), none_op()),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s1 = analyze_stack_frame(fr_ok, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28);
    assert(s1.stack_private == 1 && s1.fp_valid == 0 && s1.frame_depth == 0x48 && s1.leaf_lea_private == 1);

    /* 2. Negative: reload spilled tainted ptr from [rsp + 0x10] and return it in RAX. */
    fr_ok[6] = mk_in(0x18, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RCX, 8));
    assert(analyze_stack_frame(fr_ok, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28).stack_private == 0);

    /* 3. Negative: spill into saved-register slot [rsp + 0x40] (frame_depth=0x48, callee_saved=8). */
    fr_ok[3] = mk_in(0x0c, M(MOV), 2, mk_mem(RSP, 0x40, 8), mk_reg(RAX, 8));
    fr_ok[4] = mk_in(0x10, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RSP, 0x40, 8));
    fr_ok[6] = mk_in(0x18, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4));
    assert(analyze_stack_frame(fr_ok, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28).stack_private == 0);

    /* 4. Negative: unaligned [rsp + 0x14] spill slot rejected. */
    fr_ok[3] = mk_in(0x0c, M(MOV), 2, mk_mem(RSP, 0x14, 8), mk_reg(RAX, 8));
    fr_ok[4] = mk_in(0x10, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RSP, 0x14, 8));
    assert(analyze_stack_frame(fr_ok, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28).stack_private == 0);

    /* 5. Positive: frameless red-zone leaf spill to [rsp - 8] and [rsp - 0x80]. */
    TsoInsn rz_ok[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, -0x20)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x08, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RSP, -8, 8)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RCX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x10, M(MOV), 2, mk_mem(RSP, -0x80, 8), mk_reg(RAX, 8)),
        mk_in(0x14, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo srz = analyze_stack_frame(rz_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c);
    assert(srz.stack_private == 1 && srz.is_leaf == 1 && srz.leaf_lea_private == 1);

    /* 6. Negative: red-zone spill below -128 ([rsp - 0x88]) rejected. */
    rz_ok[4] = mk_in(0x10, M(MOV), 2, mk_mem(RSP, -0x88, 8), mk_reg(RAX, 8));
    assert(analyze_stack_frame(rz_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).stack_private == 0);

    /* 7. Negative: red-zone leaf reloading tainted slot into RAX and returning it rejected. */
    rz_ok[4] = mk_in(0x10, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RSP, -8, 8));
    rz_ok[5] = mk_in(0x14, M(NOP), 0, none_op(), none_op());
    assert(analyze_stack_frame(rz_ok, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c).stack_private == 0);
}

static void test_avx_aligned_spill_taint(void) {
    /* 1. Positive: AVX-aligned FP frame spills tainted ptr to [rsp + 0x78] (strictly inside [0, 0x80)). */
    TsoInsn avx_ok[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(PUSH), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x0c, M(PUSH), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x10, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x14, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x18, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, 0x20)),
        mk_in(0x1c, M(MOV), 2, mk_mem(RSP, 0x78, 8), mk_reg(RAX, 8)),
        mk_in(0x20, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RSP, 0x78, 8)),
        mk_in(0x24, M(MOV), 2, mk_mem(RCX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x28, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x2c, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, -0x10)),
        mk_in(0x30, M(POP), 1, mk_reg(R14, 8), none_op()),
        mk_in(0x34, M(POP), 1, mk_reg(R15, 8), none_op()),
        mk_in(0x38, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x3c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s1 = analyze_stack_frame(avx_ok, 16, NULL, 0, NULL, 0, 0, 0x00, 0x40);
    assert(s1.stack_private == 1 && s1.fp_valid == 1 && s1.frame_depth == 0x80 && s1.leaf_lea_private == 1);

    /* 2. Negative: spill into alignment padding [rsp + 0x80] rejected. */
    avx_ok[7] = mk_in(0x1c, M(MOV), 2, mk_mem(RSP, 0x80, 8), mk_reg(RAX, 8));
    avx_ok[8] = mk_in(0x20, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RSP, 0x80, 8));
    assert(analyze_stack_frame(avx_ok, 16, NULL, 0, NULL, 0, 0, 0x00, 0x40).stack_private == 0);

    /* 3. Negative: read [rbp - 0x18] while a spill slot is tainted under saw_and_align == 1 rejected. */
    avx_ok[7] = mk_in(0x1c, M(MOV), 2, mk_mem(RSP, 0x10, 8), mk_reg(RAX, 8));
    avx_ok[8] = mk_in(0x20, M(MOV), 2, mk_reg(RDX, 8), mk_mem(RBP, -0x18, 8));
    avx_ok[9] = mk_in(0x24, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4));
    assert(analyze_stack_frame(avx_ok, 16, NULL, 0, NULL, 0, 0, 0x00, 0x40).stack_private == 0);

    /* 4. Negative: write [rbp - 0x18] while a spill slot is tainted under saw_and_align == 1 rejected. */
    avx_ok[8] = mk_in(0x20, M(MOV), 2, mk_mem(RBP, -0x18, 8), mk_reg(RDI, 8));
    assert(analyze_stack_frame(avx_ok, 16, NULL, 0, NULL, 0, 0, 0x00, 0x40).stack_private == 0);
}

static void test_redzone_spill_with_call(void) {
    /* 1. Negative: red-zone spill [rsp - 8] live across a returning CALL must be rejected. */
    TsoInsn rz_call[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, -0x20)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x08, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x0c, M(CALL), 1, mk_imm(0x1f4, 4), none_op()), /* 0x200 */
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame_ip(rz_call, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 2. Negative: even if overwritten with untainted value before CALL, non-leaf cannot claim red-zone spill. */
    TsoInsn rz_call_clr[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, -0x20)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x08, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RDI, 8)),
        mk_in(0x0c, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x10, M(CALL), 1, mk_imm(0x1f0, 4), none_op()), /* 0x200 */
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame_ip(rz_call_clr, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18,
                                  NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0).stack_private == 0);

    /* 3. Positive: true leaf with identical red-zone spill and no CALL passes. */
    TsoInsn rz_no_call[] = {
        mk_in(0x00, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, -0x20)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x08, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RSP, -8, 8)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RCX, 0, 8), mk_reg(RDI, 8)),
        mk_in(0x10, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x14, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s = analyze_stack_frame(rz_no_call, 6, NULL, 0, NULL, 0, 0, 0x00, 0x18);
    assert(s.stack_private == 1 && s.is_leaf == 1 && s.leaf_lea_private == 1);
}

static void test_spill_band_and_canary_slot(void) {
    /* 1. Positive (RBP-relative): escaping LEA [rbp - 0x40] passed to CALL; spill at [rbp - 0x48]
     *    and [rbp - 0x60] are strictly below -0x40 and private; [rbp - 0x40], [rbp - 0x38], and
     *    straddling [rbp - 0x44, +8) are NOT private. */
    TsoInsn rbp_band[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RBP, -0x48, 8), mk_reg(RAX, 8)),
        mk_in(0x10, M(MOV), 2, mk_mem(RBP, -0x60, 16), mk_reg(RAX, 8)),
        mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)),
        mk_in(0x18, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x20, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sb = analyze_stack_frame(rbp_band, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28);
    assert(sb.stack_private == 0 && sb.has_priv_spill_band == 1 && sb.spill_use_rbp == 1);
    assert(sb.spill_lo == -0x80 && sb.spill_hi == -0x40);
    BbOp ok1 = mk_mem(RBP, -0x48, 8);
    BbOp ok2 = mk_mem(RBP, -0x80, 16);
    BbOp bad_at = mk_mem(RBP, -0x40, 8);
    BbOp bad_above = mk_mem(RBP, -0x38, 8);
    BbOp bad_straddle = mk_mem(RBP, -0x44, 8);
    BbOp bad_below = mk_mem(RBP, -0x88, 8);
    assert(tso_op_is_priv_stack(sb, &ok1) == 1);
    assert(tso_op_is_priv_stack(sb, &ok2) == 1);
    assert(tso_op_is_priv_stack(sb, &bad_at) == 0);
    assert(tso_op_is_priv_stack(sb, &bad_above) == 0);
    assert(tso_op_is_priv_stack(sb, &bad_straddle) == 0);
    assert(tso_op_is_priv_stack(sb, &bad_below) == 0);

    /* 2. Positive (RSP-relative + outgoing-arg exclusion): [rsp + 0] and [rsp + 0x20] written before
     *    CALL are separated by a gap > 16B. Both are excluded. The spill at
     *    [rsp + 0x40] below escaping LEA [rsp + 0x80] IS private. */
    TsoInsn rsp_band[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0xc0, 4)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, 0x00, 8), mk_reg(RAX, 8)),
        mk_in(0x08, M(MOV), 2, mk_mem(RSP, 0x20, 8), mk_reg(RBX, 8)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0x80)),
        mk_in(0x10, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x14, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0xc0, 4)),
        mk_in(0x18, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sr = analyze_stack_frame(rsp_band, 7, NULL, 0, NULL, 0, 0, 0x00, 0x1c);
    assert(sr.stack_private == 0 && sr.has_priv_spill_band == 1 && sr.spill_use_rbp == 0);
    assert(sr.spill_lo == 0x28 && sr.spill_hi == 0x80);
    BbOp out0 = mk_mem(RSP, 0x00, 8);
    BbOp out_straddle = mk_mem(RSP, 0x04, 8);
    BbOp out20 = mk_mem(RSP, 0x20, 8);
    BbOp sp40 = mk_mem(RSP, 0x40, 8);
    BbOp esc80 = mk_mem(RSP, 0x80, 8);
    assert(tso_op_is_priv_stack(sr, &out0) == 0);
    assert(tso_op_is_priv_stack(sr, &out_straddle) == 0);
    assert(tso_op_is_priv_stack(sr, &out20) == 0);
    assert(tso_op_is_priv_stack(sr, &sp40) == 1);
    assert(tso_op_is_priv_stack(sr, &esc80) == 0);

    /* 2b. The second call can reuse the first two arguments. */
    TsoInsn reused[] = {
        rsp_band[0], rsp_band[1],
        mk_in(0x08, M(MOV), 2, mk_mem(RSP, 8, 8), mk_reg(RBX, 8)),
        mk_in(0x0c, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x10, M(MOV), 2, mk_mem(RSP, 16, 8), mk_reg(RCX, 8)),
        mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 96)),
        mk_in(0x18, M(CALL), 1, mk_imm(0x200, 4), none_op()),
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0xc0, 4)),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sr_off10 = analyze_stack_frame(reused, 9, NULL, 0, NULL, 0, 0, 0, 0x24);
    assert(sr_off10.has_priv_spill_band && sr_off10.spill_lo == 24 && sr_off10.spill_hi == 96);
    assert(!tso_op_is_priv_stack(sr_off10, &reused[4].in.op[0]));

    /* 3. Non-escaping LEA at [rbp - 0x60] ignored when callee_noescape is known (so spill_hi stays
     *    -0x40), and conservatively kept as -0x60 when callee_noescape is NULL. */
    TsoInsn non_esc_low[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RBP, -0x60)),
        mk_in(0x10, M(MOV), 2, mk_mem(RAX, 0, 8), mk_reg(RSI, 8)),
        mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)),
        mk_in(0x18, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x1c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x20, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo snl_null = analyze_stack_frame(non_esc_low, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28);
    assert(snl_null.stack_private == 0 && snl_null.has_priv_spill_band == 1 && snl_null.spill_hi == -0x60);
    TsoStackInfo snl = analyze_stack_frame_ip(non_esc_low, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28,
                                              NULL, 0, mock_callee_noescape, NULL, NULL, 0, 0);
    assert(snl.stack_private == 0 && snl.has_priv_spill_band == 1 && snl.spill_hi == -0x40);

    /* 4. Adversarial negative: subtracting from escaping LEA disables spill band. */
    TsoInsn neg_arith[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40)),
        mk_in(0x10, M(SUB), 2, mk_reg(RDI, 8), mk_imm(0x10, 4)),
        mk_in(0x14, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(neg_arith, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24).has_priv_spill_band == 0);

    /* 4b. Adversarial negative: neg_arith above min_esc_disp (lea rdi, [rbp+0x10]; sub rdi, 0x20; call)
     *     must still disable spill band. */
    TsoInsn neg_arith_above[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x0c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, 0x10)),
        mk_in(0x10, M(SUB), 2, mk_reg(RDI, 8), mk_imm(0x20, 4)),
        mk_in(0x14, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(neg_arith_above, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24).has_priv_spill_band == 0);

    /* 5. Adversarial negative: indexed stack LEA disables spill band. */
    BbOp idx_lea = mk_agen(RBP, -0x40);
    idx_lea.index = RAX;
    idx_lea.scale = 1;
    rbp_band[5] = mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), idx_lea);
    assert(analyze_stack_frame(rbp_band, 10, NULL, 0, NULL, 0, 0, 0x00, 0x28).has_priv_spill_band == 0);
    rbp_band[5] = mk_in(0x14, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x40));

    /* 6. Adversarial negative: AVX-aligned frame with RBP LEA disables spill band. */
    TsoInsn avx_rbp_lea[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x0c, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x10, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, -0x20)),
        mk_in(0x14, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x18, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, 0)),
        mk_in(0x1c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x20, M(RET), 0, none_op(), none_op()),
    };
    assert(analyze_stack_frame(avx_rbp_lea, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24).has_priv_spill_band == 0);

    /* 7. Adversarial negative: AND-down on escaping LEA disables spill band. */
    neg_arith[4] = mk_in(0x10, M(AND), 2, mk_reg(RDI, 8), mk_imm(-16, 4));
    assert(analyze_stack_frame(neg_arith, 9, NULL, 0, NULL, 0, 0, 0x00, 0x24).has_priv_spill_band == 0);

    /* 8. Adversarial negative: contiguous outgoing args [rsp+0], [rsp+8], [rsp+0x10] all excluded. */
    TsoInsn multi_out[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, 0x00, 8), mk_reg(RAX, 8)),
        mk_in(0x08, M(MOV), 2, mk_mem(RSP, 0x08, 8), mk_reg(RBX, 8)),
        mk_in(0x0c, M(MOV), 2, mk_mem(RSP, 0x10, 8), mk_reg(RCX, 8)),
        mk_in(0x10, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0x40)),
        mk_in(0x14, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x18, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(0x1c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo smo = analyze_stack_frame(multi_out, 8, NULL, 0, NULL, 0, 0, 0x00, 0x20);
    assert(smo.has_priv_spill_band == 1 && smo.spill_lo == 0x18 && smo.spill_hi == 0x40);

    /* 9. Canary slot positive & negative tests. */
    const uint64_t guard_got = 0x50000;
    BbOp rip_guard = mk_mem(0xfe, (int64_t)(guard_got - (0x0c + 4)), 8);
    BbOp guard_deref = mk_mem(RAX, 0, 8);
    BbOp rip_guard2 = mk_mem(0xfe, (int64_t)(guard_got - (0x24 + 4)), 8);
    TsoInsn canary_ok[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x0c, M(MOV), 2, mk_reg(RAX, 8), rip_guard),
        mk_in(0x10, M(MOV), 2, mk_reg(RAX, 8), guard_deref),
        mk_in(0x14, M(MOV), 2, mk_mem(RBP, -8, 8), mk_reg(RAX, 8)),
        mk_in(0x18, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, 0x10)),
        mk_in(0x1c, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x20, M(NOP), 0, none_op(), none_op()),
        mk_in(0x24, M(MOV), 2, mk_reg(RAX, 8), rip_guard2),
        mk_in(0x28, M(MOV), 2, mk_reg(RAX, 8), guard_deref),
        mk_in(0x2c, M(CMP), 2, mk_reg(RAX, 8), mk_mem(RBP, -8, 8)),
        mk_in(0x30, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x34, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x38, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sc = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                   0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(sc.stack_private == 0 && sc.has_canary_slot == 1 && sc.canary_use_rbp == 1 && sc.canary_disp == -8);
    BbOp can_op = mk_mem(RBP, -8, 8);
    BbOp can_4 = mk_mem(RBP, -8, 4);
    BbOp esc_p10 = mk_mem(RBP, 0x10, 8);
    TsoStackInfo sc_only = sc;
    sc_only.has_priv_spill_band = 0;
    assert(tso_op_is_priv_stack(sc_only, &can_op) == 1);
    assert(tso_op_is_priv_stack(sc_only, &can_4) == 0);
    assert(tso_op_is_priv_stack(sc, &esc_p10) == 0);

    /* A store before the guard may already have published a stack pointer. */
    TsoInsn early[16];
    memcpy(early, canary_ok, 5 * sizeof(*early));
    early[5] = mk_in(0x14, M(MOV), 2, mk_mem(RSI, 0, 8), mk_reg(RDI, 8));
    for (size_t j = 6; j < 16; ++j) {
        early[j] = canary_ok[j-1];
        early[j].off += 4;
    }
    TsoStackInfo se = analyze_stack_frame_ip_guard(early, 16, NULL, 0, NULL, 0, 0,
                                                   0, 64, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(!se.canary_prologue_plain && !se.has_canary_slot);

    /* A derived pointer can publish the guard after the entry store. */
    TsoInsn alias[15];
    memcpy(alias, canary_ok, sizeof(alias));
    alias[5].in.op[0].disp = -32;
    alias[6].in.op[1].disp = -16;
    alias[7] = mk_in(0x1c, M(SUB), 2, mk_reg(RDI, 8), mk_imm(16, 1));
    alias[8] = mk_in(0x20, M(CALL), 1, mk_imm(0x100, 4), none_op());
    alias[9] = mk_in(0x24, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RBP, -32, 8));
    alias[10] = mk_in(0x28, M(NOP), 0, none_op(), none_op());
    alias[11] = mk_in(0x2c, M(NOP), 0, none_op(), none_op());
    TsoStackInfo sa = analyze_stack_frame_ip_guard(alias, 15, NULL, 0, NULL, 0, 0,
                                                   0, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    /* Soundness: canary store must NOT be relaxed when slot address may be aliased/escaped. */
    assert(!sa.canary_prologue_plain && !sa.has_canary_slot);
    assert(!tso_op_is_priv_stack(sa, &alias[5].in.op[0]));
    assert(!tso_op_is_priv_stack(sa, &alias[9].in.op[1]));

    /* Negative canary: overwritten in body -> rejected. */
    canary_ok[8] = mk_in(0x20, M(MOV), 2, mk_mem(RBP, -8, 8), mk_reg(RBX, 8));
    TsoStackInfo sc_ow = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                      0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(sc_ow.has_canary_slot == 0);

    /* Negative canary: address-taken via LEA [rbp - 8] -> rejected. */
    canary_ok[8] = mk_in(0x20, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RBP, -8));
    TsoStackInfo sc_lea = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                       0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(!sc_lea.has_canary_slot && !sc_lea.canary_prologue_plain);

    /* Negative canary: address-taken below canary via LEA [rbp - 0x40] -> rejected (load AND store). */
    canary_ok[8] = mk_in(0x20, M(LEA), 2, mk_reg(RSI, 8), mk_agen(RBP, -0x40));
    TsoStackInfo sc_below = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                         0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(!sc_below.has_canary_slot && !sc_below.canary_prologue_plain);
    assert(!tso_op_is_priv_stack(sc_below, &canary_ok[5].in.op[0]));
    assert(!tso_op_is_priv_stack(sc_below, &canary_ok[11].in.op[1]));

    /* Negative canary: GPR copy of RBP -> rejected. */
    canary_ok[8] = mk_in(0x20, M(MOV), 2, mk_reg(RBX, 8), mk_reg(RBP, 8));
    TsoStackInfo sc_rbp = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                       0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(sc_rbp.has_canary_slot == 0);

    /* Negative canary: GPR copy of RSP -> rejected. */
    canary_ok[8] = mk_in(0x20, M(MOV), 2, mk_reg(RBX, 8), mk_reg(RSP, 8));
    TsoStackInfo sc_rsp = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                       0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(sc_rsp.has_canary_slot == 0);

    /* Negative canary: PUSH rsp -> rejected. */
    canary_ok[8] = mk_in(0x20, M(PUSH), 1, mk_reg(RSP, 8), none_op());
    TsoStackInfo sc_prsp = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                        0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(sc_prsp.has_canary_slot == 0);

    /* Negative canary: string op (rep stosb) -> rejected. */
    canary_ok[8] = mk_in(0x20, M(STOSB), 0, none_op(), none_op());
    canary_ok[8].in.rep = 1;
    TsoStackInfo sc_stos = analyze_stack_frame_ip_guard(canary_ok, 15, NULL, 0, NULL, 0, 0,
                                                        0x00, 0x3c, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(sc_stos.has_canary_slot == 0);

    /* Negative canary: AVX-aligned frame with RBP-relative OP_AGEN -> rejected. */
    TsoInsn canary_avx_rbp[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(0x0c, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x10, M(MOV), 2, mk_reg(RAX, 8), mk_mem(0xfe, (int64_t)(guard_got - (0x10 + 4)), 8)),
        mk_in(0x14, M(MOV), 2, mk_reg(RAX, 8), guard_deref),
        mk_in(0x18, M(MOV), 2, mk_mem(RSP, 0x38, 8), mk_reg(RAX, 8)),
        mk_in(0x1c, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RBP, 0x10)),
        mk_in(0x20, M(CALL), 1, mk_imm(0x100, 4), none_op()),
        mk_in(0x24, M(LEA), 2, mk_reg(RSP, 8), mk_agen(RBP, 0)),
        mk_in(0x28, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x2c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo sc_avx = analyze_stack_frame_ip_guard(canary_avx_rbp, 12, NULL, 0, NULL, 0, 0,
                                                       0x00, 0x30, NULL, 0, NULL, NULL, NULL, 0, 0, guard_got);
    assert(sc_avx.has_canary_slot == 0);
}

static void test_spill_band_bounds(void) {
    TsoInsn avx[] = {
        mk_in(0, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(4, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(8, M(AND), 2, mk_reg(RSP, 8), mk_imm(-32, 1)),
        mk_in(12, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x80, 4)),
        mk_in(16, M(MOV), 2, mk_mem(RSP, 0x60, 8), mk_reg(RAX, 8)),
        mk_in(20, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 0x70)),
        mk_in(24, M(CALL), 1, mk_imm(256, 4), none_op()),
        mk_in(28, M(MOV), 2, mk_reg(RSP, 8), mk_reg(RBP, 8)),
        mk_in(32, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(36, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo info = analyze_stack_frame(avx, 10, NULL, 0, NULL, 0, 0, 0, 40);
    assert(info.has_priv_spill_band && !info.spill_use_rbp && info.spill_lo == 0x68 && info.spill_hi == 0x70);
    assert(!tso_op_is_priv_stack(info, &avx[4].in.op[0]));

    /* The isolated +24 write before the last returning call counts too. */
    TsoInsn edges[] = {
        mk_in(0, M(MOV), 2, mk_mem(RSP, 0, 8), mk_reg(RAX, 8)),
        mk_in(4, M(JMP), 1, mk_imm(12, 4), none_op()),
        mk_in(8, M(MOV), 2, mk_mem(RSP, 8, 8), mk_reg(RAX, 8)),
        mk_in(12, M(CALL), 1, mk_imm(256, 4), none_op()),
        mk_in(16, M(CALL), 1, mk_imm(256, 4), none_op()),
        mk_in(20, M(MOV), 2, mk_mem(RSP, 24, 8), mk_reg(RAX, 8)),
        mk_in(24, M(CALL), 1, mk_imm(256, 4), none_op()),
        mk_in(28, M(RET), 0, none_op(), none_op()),
    };
    const uint8_t noret[8] = {[3] = 1};
    assert(tso_outgoing_prefix(edges, 5, noret, NULL, NULL, 0) == 8);
    assert(tso_outgoing_prefix(edges, 8, noret, NULL, NULL, 0) == 32);
    edges[1] = mk_in(4, M(JMP), 1, mk_reg(RDX, 8), none_op());
    const uint64_t jt[] = {16, 24};
    assert(tso_outgoing_prefix(edges, 8, noret, NULL, jt, 2) == 32);

    /* Distinct stores, repeated stores, distinct and repeated LEA seeds. */
    TsoInsn many[160];
    size_t n = 0;
    many[n] = mk_in(4*n, M(SUB), 2, mk_reg(RSP, 8), mk_imm(2048, 4));
    ++n;
    for (int j = 0; j < 80; ++j, ++n)
        many[n] = mk_in(4*n, M(MOV), 2, mk_mem(RSP, 8*(j%70), 8), mk_reg(RSI, 8));
    for (int j = 0; j < 48; ++j, ++n)
        many[n] = mk_in(4*n, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 1024 + 8*(j%40)));
    many[n] = mk_in(4*n, M(CALL), 1, mk_imm(256, 4), none_op());
    ++n;
    many[n] = mk_in(4*n, M(ADD), 2, mk_reg(RSP, 8), mk_imm(2048, 4));
    ++n;
    many[n] = mk_in(4*n, M(RET), 0, none_op(), none_op());
    ++n;
    info = analyze_stack_frame(many, n, NULL, 0, NULL, 0, 0, 0, 4*n);
    assert(info.has_priv_spill_band && info.spill_lo == 560 && info.spill_hi == 1024);
    /* An earlier escape must not hide arithmetic on a later duplicate seed. */
    many[n-6] = mk_in(4*(n-6), M(CALL), 1, mk_imm(256, 4), none_op());
    many[n-4] = mk_in(4*(n-4), M(SUB), 2, mk_reg(RDI, 8), mk_imm(32, 1));
    assert(!analyze_stack_frame(many, n, NULL, 0, NULL, 0, 0, 0, 4*n).has_priv_spill_band);

    TsoInsn idx[] = {
        mk_in(0, M(SUB), 2, mk_reg(RSP, 8), mk_imm(128, 4)),
        mk_in(4, M(MOV), 2, mk_reg(RCX, 4), mk_reg(RDX, 4)),
        mk_in(8, M(NOP), 0, none_op(), none_op()),
        mk_in(12, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 64)),
        mk_in(16, M(AND), 2, mk_reg(RDI, 4), mk_imm(-16, 1)),
        mk_in(20, M(CALL), 1, mk_imm(256, 4), none_op()),
        mk_in(24, M(ADD), 2, mk_reg(RSP, 8), mk_imm(128, 4)),
        mk_in(28, M(RET), 0, none_op(), none_op()),
    };
    idx[3].in.op[1].index = RCX;
    idx[3].in.op[1].scale = 4;
    for (int width = 1; width <= 8; width *= 2) {
        idx[4].in.op[0].size = width;
        info = analyze_stack_frame_ip(idx, 8, NULL, 0, NULL, 0, 0, 0, 32, NULL, 0,
                                      mock_callee_noescape, NULL, NULL, 0, 0);
        assert(!info.stack_private);
        if (width == 4) assert(info.has_priv_spill_band && info.spill_hi == 64);
        else assert(!info.has_priv_spill_band);
    }
    /* A variable shift count can be zero, so it cannot prove a dword write. */
    idx[4] = mk_in(16, M(SHR), 2, mk_reg(RDI, 4), mk_reg(RCX, 1));
    assert(!analyze_stack_frame(idx, 8, NULL, 0, NULL, 0, 0, 0, 32).has_priv_spill_band);

    /* A proven first index does not prove the index on a derived base. */
    TsoInsn derived[] = {
        idx[0], idx[1], idx[2], idx[3],
        mk_in(16, M(MOV), 2, mk_reg(RAX, 8), mk_imm(-32, 8)),
        mk_in(20, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RDI, 0)),
        mk_in(24, M(CALL), 1, mk_imm(256, 4), none_op()),
        mk_in(28, M(MOV), 2, mk_mem(RSP, 32, 4), mk_reg(RDX, 4)),
        mk_in(32, M(ADD), 2, mk_reg(RSP, 8), mk_imm(128, 4)),
        mk_in(36, M(RET), 0, none_op(), none_op()),
    };
    derived[5].in.op[1].index = RAX;
    derived[5].in.op[1].scale = 1;
    info = analyze_stack_frame(derived, 10, NULL, 0, NULL, 0, 0, 0, 40);
    assert(!info.has_priv_spill_band && !tso_op_is_priv_stack(info, &derived[7].in.op[0]));
    derived[4] = mk_in(16, M(MOV), 2, mk_reg(RAX, 4), mk_reg(RDX, 4));
    assert(analyze_stack_frame(derived, 10, NULL, 0, NULL, 0, 0, 0, 40).has_priv_spill_band);
    /* AND edi zero-extends but cannot erase taint before 64-bit reconstruction. */
    derived[4] = mk_in(16, M(AND), 2, mk_reg(RDI, 4), mk_imm(-16, 1));
    derived[5] = mk_in(20, M(ADD), 2, mk_reg(RDI, 8), mk_reg(RAX, 8));
    assert(!analyze_stack_frame(derived, 10, NULL, 0, NULL, 0, 0, 0, 40).has_priv_spill_band);

    idx[4] = mk_in(16, M(NOP), 0, none_op(), none_op());
    const uint64_t target = 12;
    assert(!analyze_stack_frame(idx, 8, &target, 1, NULL, 0, 0, 0, 32).has_priv_spill_band);
    idx[2] = mk_in(8, M(MOVSXD), 2, mk_reg(RCX, 8), mk_reg(RCX, 4));
    assert(!analyze_stack_frame(idx, 8, NULL, 0, NULL, 0, 0, 0, 32).has_priv_spill_band);
    idx[2] = mk_in(8, M(NEG), 1, mk_reg(RCX, 8), none_op());
    assert(!analyze_stack_frame(idx, 8, NULL, 0, NULL, 0, 0, 0, 32).has_priv_spill_band);
}

static uint32_t mock_callee_sa(uint64_t target, void *ctx) {
    (void)ctx;
    if (target == 0x1000) return 0;
    if (target == 0x2000) return 8;
    return UINT32_MAX;
}

static uint8_t mock_callee_ne_sa(uint64_t target, void *ctx) {
    (void)ctx;
    if (target == 0x1000) return 0x00u; /* escapes all args if passed, but reads 0 stack arg bytes */
    if (target == 0x2000) return 0x3fu; /* escapes no args, but reads 8 stack arg bytes */
    return 0x00u;
}

static void test_callee_stack_args(void) {
    /* Local bound: 0 bytes (leaf & FP) */
    TsoInsn leaf0[] = {
        mk_in(0x00, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RDI, 8, 8)),
        mk_in(0x04, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_local_max_stack_arg_bytes(leaf0, 2, NULL, 0, 0, 0x00, 0x08, 0, 0, NULL, 0, 0) == 0);

    TsoInsn fp8[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RBP, 0x10, 8)),
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_local_max_stack_arg_bytes(fp8, 5, NULL, 0, 0, 0x00, 0x14, 0, 0, NULL, 0, 0) == 8);

    fp8[2].in.op[1].disp = 0x18;
    assert(tso_local_max_stack_arg_bytes(fp8, 5, NULL, 0, 0, 0x00, 0x14, 0, 0, NULL, 0, 0) == 16);

    /* Frameless [rsp + pro_depth + 8] */
    TsoInsn fr8[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RSP, 0x28, 8)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_local_max_stack_arg_bytes(fr8, 4, NULL, 0, 0, 0x00, 0x10, 0, 0, NULL, 0, 0) == 8);

    /* Negative: indexed [rbp+idx] -> UINT32_MAX */
    BbOp rbp_idx = mk_mem(RBP, 0x10, 8);
    rbp_idx.index = RCX;
    rbp_idx.scale = 8;
    fp8[2].in.op[1] = rbp_idx;
    assert(tso_local_max_stack_arg_bytes(fp8, 5, NULL, 0, 0, 0x00, 0x14, 0, 0, NULL, 0, 0) == UINT32_MAX);

    /* Negative: escaping RBP/RSP -> UINT32_MAX */
    fp8[2] = mk_in(0x08, M(MOV), 2, mk_reg(RAX, 8), mk_reg(RBP, 8));
    assert(tso_local_max_stack_arg_bytes(fp8, 5, NULL, 0, 0, 0x00, 0x14, 0, 0, NULL, 0, 0) == UINT32_MAX);

    /* Negative: computed_jump -> UINT32_MAX */
    assert(tso_local_max_stack_arg_bytes(leaf0, 2, NULL, 0, 1, 0x00, 0x08, 0, 0, NULL, 0, 0) == UINT32_MAX);

    /* Negative: unverified indirect tail -> UINT32_MAX */
    TsoInsn ind_tail[] = {
        mk_in(0x00, M(PUSH), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x04, M(MOV), 2, mk_reg(RBP, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x0c, M(JMP), 1, mk_reg(RAX, 8), none_op()),
    };
    assert(tso_local_max_stack_arg_bytes(ind_tail, 4, NULL, 0, 0, 0x00, 0x10, 0, 0, NULL, 0, 0) == UINT32_MAX);

    /* Negative: INT3 -> UINT32_MAX */
    TsoInsn int3_fn[] = {
        mk_in(0x00, M(INT3), 0, none_op(), none_op()),
        mk_in(0x04, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_local_max_stack_arg_bytes(int3_fn, 2, NULL, 0, 0, 0x00, 0x08, 0, 0, NULL, 0, 0) == UINT32_MAX);

    /* tso_outgoing_prefix_sa: skips K=0, caps finite K=8, keeps unbounded */
    TsoInsn out_fn[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(MOV), 2, mk_mem(RSP, 0x20, 8), mk_reg(RDI, 8)),
        mk_in(0x08, M(CALL), 1, mk_imm(0x1000 - 0x08, 4), none_op()),
        mk_in(0x0c, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    assert(tso_outgoing_prefix_sa(out_fn, 5, NULL, NULL, NULL, 0, NULL, NULL) == 0x28);
    assert(tso_outgoing_prefix_sa(out_fn, 5, NULL, NULL, NULL, 0, mock_callee_sa, NULL) == 0);
    out_fn[2].in.op[0].disp = 0x2000 - 0x08;
    assert(tso_outgoing_prefix_sa(out_fn, 5, NULL, NULL, NULL, 0, mock_callee_sa, NULL) == 8);
    out_fn[2].in.op[0].disp = 0x3000 - 0x08;
    assert(tso_outgoing_prefix_sa(out_fn, 5, NULL, NULL, NULL, 0, mock_callee_sa, NULL) == 0x28);

    /* tso_taint_non_escaping_sa: preserves st across K==0 call with clean arg regs, rejects K==8 or tainted arg */
    TsoInsn sp_fn[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x04, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, 0x20)),
        mk_in(0x08, M(MOV), 2, mk_mem(RSP, 0x10, 8), mk_reg(RAX, 8)),
        mk_in(0x0c, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x10, M(CALL), 1, mk_imm(0x1000 - 0x10, 4), none_op()),
        mk_in(0x14, M(MOV), 2, mk_reg(RAX, 8), mk_mem(RSP, 0x10, 8)),
        mk_in(0x18, M(MOV), 2, mk_reg(RCX, 8), mk_mem(RAX, 0, 8)),
        mk_in(0x1c, M(XOR), 2, mk_reg(RAX, 4), mk_reg(RAX, 4)),
        mk_in(0x20, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x40, 4)),
        mk_in(0x24, M(RET), 0, none_op(), none_op()),
    };
    uint8_t sp_tail[10] = {0, 0, 0, 0, 0, 0, 0, 0, 1, 1};
    /* Positive: K == 0 preserves st, dereference never escapes. */
    assert(tso_taint_non_escaping_sa(sp_fn, 10, 0, 0, 0, 0x00, 0x28, NULL, sp_tail, 0,
                                     mock_callee_ne_sa, mock_callee_sa, NULL,
                                     0, NULL, 0, 0, 1, 0, 0x40, 0, 0) == 1);
    /* Negative: K == 8 rejects while st != 0. */
    sp_fn[4].in.op[0].disp = 0x2000 - 0x10;
    assert(tso_taint_non_escaping_sa(sp_fn, 10, 0, 0, 0, 0x00, 0x28, NULL, sp_tail, 0,
                                     mock_callee_ne_sa, mock_callee_sa, NULL,
                                     0, NULL, 0, 0, 1, 0, 0x40, 0, 0) == 0);
    /* Negative: tainted RDI passed to escaping K == 0 callee is STILL rejected. */
    sp_fn[4].in.op[0].disp = 0x1000 - 0x10;
    sp_fn[3] = mk_in(0x0c, M(MOV), 2, mk_reg(RDI, 8), mk_reg(RAX, 8));
    assert(tso_taint_non_escaping_sa(sp_fn, 10, 0, 0, 0, 0x00, 0x28, NULL, sp_tail, 0,
                                     mock_callee_ne_sa, mock_callee_sa, NULL,
                                     0, NULL, 0, 0, 1, 0, 0x40, 0, 0) == 0);
}

static void test_taint_dead_ends(void) {
    TsoInsn list[] = {
        mk_in(0, M(SUB), 2, mk_reg(RSP, 8), mk_imm(64, 4)),
        mk_in(4, M(LEA), 2, mk_reg(RAX, 8), mk_agen(RSP, 32)),
        mk_in(8, M(UD2), 0, none_op(), none_op()),
        mk_in(12, M(MOV), 2, mk_mem(RSI, 0, 8), mk_reg(RAX, 8)),
        mk_in(16, M(ADD), 2, mk_reg(RSP, 8), mk_imm(64, 4)),
        mk_in(20, M(RET), 0, none_op(), none_op()),
    };
    const int ends[] = {M(UD2), M(HLT), M(INT3)};
    for (int i = 0; i < 3; ++i) {
        list[2].in.mnemonic = ends[i];
        TsoStackInfo info = analyze_stack_frame(list, 6, NULL, 0, NULL, 0, 0, 0, 24);
        assert(info.stack_private == (ends[i] != M(INT3)));
        assert(!info.has_priv_spill_band);
    }

    /* UD2/HLT preserve spill_band when has_interp=0; INT3 rejects spill_band. */
    TsoInsn sb[] = {
        mk_in(0, M(SUB), 2, mk_reg(RSP, 8), mk_imm(64, 4)),
        mk_in(4, M(LEA), 2, mk_reg(RDI, 8), mk_agen(RSP, 32)),
        mk_in(8, M(MOV), 2, mk_mem(RSI, 0, 8), mk_reg(RDI, 8)),
        mk_in(12, M(UD2), 0, none_op(), none_op()),
        mk_in(16, M(ADD), 2, mk_reg(RSP, 8), mk_imm(64, 4)),
        mk_in(20, M(RET), 0, none_op(), none_op()),
    };
    for (int i = 0; i < 3; ++i) {
        sb[3].in.mnemonic = ends[i];
        const int is_int3 = (ends[i] == M(INT3));
        TsoStackInfo info = analyze_stack_frame_ex(sb, 6, NULL, 0, NULL, 0, 0, 0, 24, NULL, is_int3);
        assert(info.stack_private == 0);
        assert(info.has_priv_spill_band == (is_int3 ? 0 : 1));
    }
}

int main(void) {
    test_pure_fp_and_bounds();
    test_lea_and_rsp_escapes();
    test_fixed_rsp_depth_and_straddle();
    test_mid_body_push_pop();
    test_pop_rbp_then_mem_and_patch_and_computed_and_lock();
    test_edge_cases();
    test_callee_save_private();
    test_epilogue_indirect_tail();
    test_frameless_pop_rbp();
    test_avx_aligned_prologue_and_lea_epilogue();
    test_leaf_non_escaping_lea();
    test_avx_aligned_callee_save_with_rsp_lea();
    test_red_zone_leaf();
    test_partial_xchg_xadd_cmpxchg_taint();
    test_cmpxchg16b_and_mulx_taint();
    test_interprocedural_non_escaping();
    test_clean_indirect_call_taint();
    test_jump_table_taint();
    test_string_ops_taint();
    test_tail_call_taint();
    test_private_stack_spill_taint();
    test_frameless_and_redzone_spill_taint();
    test_avx_aligned_spill_taint();
    test_redzone_spill_with_call();
    test_large_func_over_4096();
    test_spill_band_and_canary_slot();
    test_spill_band_bounds();
    test_callee_stack_args();
    test_taint_dead_ends();
    puts("test_tso_stack: PASS");
    return 0;
}
