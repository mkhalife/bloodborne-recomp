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
        mk_in(0x0c, M(POP), 1, mk_reg(RBP, 8), none_op()),
        mk_in(0x10, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s1 = analyze_stack_frame(lea_rbp, 5, NULL, 0, NULL, 0, 0, 0x00, 0x14);
    assert(s1.stack_private == 0);

    TsoInsn mov_rsp[] = {
        mk_in(0x00, M(SUB), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x04, M(MOV), 2, mk_reg(RDI, 8), mk_reg(RSP, 8)),
        mk_in(0x08, M(ADD), 2, mk_reg(RSP, 8), mk_imm(0x20, 4)),
        mk_in(0x0c, M(RET), 0, none_op(), none_op()),
    };
    TsoStackInfo s2 = analyze_stack_frame(mov_rsp, 4, NULL, 0, NULL, 0, 0, 0x00, 0x10);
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
    assert(tso_op_is_priv_stack(s, &ok) == 1);
    assert(tso_op_is_priv_stack(s, &straddle) == 0);
    assert(tso_op_is_priv_stack(s, &above) == 0);
    assert(tso_op_is_priv_stack(s, &neg) == 0);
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
    assert(analyze_stack_frame(smovsd, 2, NULL, 0, NULL, 0, 0, 0x00, 0x08).stack_private == 0);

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
}

int main(void) {
    test_pure_fp_and_bounds();
    test_lea_and_rsp_escapes();
    test_fixed_rsp_depth_and_straddle();
    test_mid_body_push_pop();
    test_pop_rbp_then_mem_and_patch_and_computed_and_lock();
    test_edge_cases();
    puts("test_tso_stack: PASS");
    return 0;
}
