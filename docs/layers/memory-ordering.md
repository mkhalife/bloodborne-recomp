# x86 memory ordering

[← The PS4 layers](README.md)

x86 keeps a strict order for how one core's reads and writes become visible to the others. arm64
does not, and the game publishes data between threads with plain stores, which relies on x86's order.

## What we did

Every guest load (except immutable `.rodata`, which already uses `rc_ld_ro`/`rc_vld_ro`) acquires
and every store releases by default (`BB_RECOMP_TSO=strict`), in both the translator and the
generated code. Without it, data published between threads goes missing: glyphs rendered by a
worker did.

Two opt-in modes relax accesses assumed not to race across threads:

- `BB_RECOMP_TSO=stack` runs a conservative per-function escape and frame-depth analysis
  (`tools/recomp/tso_stack.h`, tested by `tests/test_tso_stack.c`) and emits plain loads/stores for:
  1. **Private stack-frame accesses** (fixed `RSP` depth, valid `RBP` frame pointer without
     escape, including single power-of-2 AVX-aligned `AND rsp, -ALIGN` prologues in `fp_valid`
     functions paired with matching `lea rsp, [rbp - callee_saved_bytes]` epilogues when RBP has
     not been restored, excluding `setjmp` callers, prologue `PUSH [rsp+N]`, non-8-byte frame ops,
     `PUSHF*`/`POPF*`, non-contiguous decodes, and live patches inside epilogue tails).
  2. **Callee-saved register spills** (`callee_save_private`: prologue `PUSH` / epilogue `POP` or
     `LEAVE` when `RSP` never escapes, no `LEA` targets `[rbp - callee_saved_bytes .. rbp)`, and
     epilogue `POP` count matches prologue pushes), even when body `LEA [rbp - d]` prevents full
     `stack_private`.
  3. **Direct `CALL`/`RET`/tail-call return addresses** (each thread executes on its own call
     stack and `setjmp` callers stay excluded).
  4. **Generic ELF `R_X86_64_GLOB_DAT` GOT slots** (`ro_got`, full-span covered, gated behind
     `tso_stack` so `strict` leaves `ph[1]` GOT slots unchanged).
  It assumes callees do not publish the address of an incoming stack argument, which a
  per-function analysis cannot see.
- `BB_RECOMP_TSO=sync` enables `stack` and adds whole-function relaxation for functions whose every
  access is to their own frame or `.rodata`.

`build_library.py` includes `BB_RECOMP_TSO` (defaulting to `strict`) in its build cache key so
cached objects from different modes are never mixed.

## Where it stands

28% (opt-in via `BB_RECOMP_TSO=stack`; `strict` stays the default until a long phone play session
passes): across all 181,570 functions, 145,068 pass `stack_private` (+26 from AVX-aligned
prologues and `lea rsp` epilogues), 29,227 pass `callee_save_only`, 54,895 pass `fp_valid` (+26),
and 23 `ro_got` slots are detected generically from `PT_DYNAMIC`/`DT_SCE_RELA` (plus 5,220
epilogue indirect tail-calls recovered, leaving 3,920 indirect jumps). AVX-aligned prologue and
`lea rsp` epilogue support adds +1,123 plain accesses over the prior `stack` baseline (1,494,787
→ 1,495,910 of 4,954,584 total, 30.19%, including `.rodata` and `ro_got`; `func` 0, `live` 0).

- **iOS ARM64 codegen** (`arm64-apple-ios18.0 -march=armv8.4-a -O2`, 10 of 357 files, static
  counts; iPhone CPU time not measured yet): vs `strict`, `ldapr*` 89,064 → 66,589 (-25.2%),
  `stlr*` 67,275 → 40,600 (-39.7%), `dmb` 142,983 → 95,314 (-33.3%), total ordered ops 299,322 →
  202,503 (-32.3%). The 10-file sample measures `__TEXT,__text` at 6,793,628 B and `__DATA,__bss`
  at 0 B (71 shared `di_<stub>` slots replacing 17,097 per-callsite `di_host` slots, plus
  `d_<off>` caching, `api = rc` hoisting, `rc_tsc()` inlining, and `__builtin_trap()` after
  `no_return()` calls).
- **Mac validation** (Apple M6, Central Yharnam `1024×720`, 40 FPS cap): alternating A/B measured
  146.5% CPU (mean of 146.5% / 146.5%) vs 158.0% (mean of 150.3% / 165.7%) on `e0ac080`, a -11.5
  CPU-point (-7.3%) reduction with macOS `librecomp.dylib` at 256M (down from 315M). Note that
  `fuzz_recomp` runs in snippet mode (ordered accesses), so relaxed output is covered by
  `test_tso_stack` and game runs.

Only arm64 needs this layer. x86-64 keeps this order in hardware.

## What is left

A long play session on iPhone with `BB_RECOMP_TSO=stack` before considering it as the default, and
keeping ordering only around the engine's synchronization for shared-memory scalar accesses (which
needs the generator's analysis, a safety case and a long play session, because a mistake here shows
up as rare corruption).
