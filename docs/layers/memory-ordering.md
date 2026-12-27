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
  (`tools/recomp/tso_stack.h`, tested by `tests/test_tso_stack.c`) and emits plain loads/stores for
  provably-private stack-frame accesses (fixed `RSP` depth, valid `RBP` frame pointer without
  escape, excluding `setjmp` callers, prologue `PUSH [rsp+N]`, non-8-byte frame ops, `PUSHF*`/
  `POPF*`, non-contiguous decodes, and live patches inside epilogue tails) and direct
  `CALL`/`RET`/tail-call return addresses (each thread executes on its own call stack and `setjmp`
  callers stay excluded). It assumes callees do not publish the address of an incoming stack
  argument, which a per-function analysis cannot see.
- `BB_RECOMP_TSO=sync` enables `stack` and adds whole-function relaxation for functions whose every
  access is to their own frame or `.rodata`.

`build_library.py` includes `BB_RECOMP_TSO` (defaulting to `strict`) in its build cache key so
cached objects from different modes are never mixed.

## Where it stands

20% (opt-in via `BB_RECOMP_TSO=stack`; `strict` stays the default until a long phone play session
passes): across all 181,570 functions, 140,260 (77.2%) pass `stack_private` and 50,087 (27.6%)
pass `fp_valid`. `stack` newly relaxes 1,010,733 of 4,954,560 accesses (20.40%: `stack` 490,766
at 9.91%, `ret` 519,967 at 10.49%); together with the 67,007 (1.35%) `.rodata` loads already plain
in `strict`, 1,077,740 accesses (21.75%) are plain (`func` 0, `live` 0).

- **iOS ARM64 codegen** (`arm64-apple-ios18.0 -march=armv8.4-a -O2`, 10 of 357 files):
  `ldapr*` 89,064 → 74,950 (-15.8%), `stlr*` 67,275 → 46,914 (-30.3%), `dmb` 142,983 → 108,476
  (-24.1%), total ordered ops 299,322 → 230,340 (-23.0%). macOS `librecomp.dylib` shrank from
  341M to 315M (-7.6%).
- **Mac validation** (Apple M6, Central Yharnam `1024×720`, 40 FPS cap): alternating A/B showed no
  wall-clock CPU gain on M6 (consistent with upstream's M3 Pro frame test). Across title, Central
  Yharnam (steady and under CPU contention), Cleric Beast, Living Failures, Forbidden Woods, and
  Metal validation runs, gameplay stages held 39.97–40.00 FPS with zero evictions, zero GC frees,
  zero write faults per second, and zero unexpected Metal validation errors. Note that
  `fuzz_recomp` runs in snippet mode (ordered accesses), so relaxed output is covered by
  `test_tso_stack` and game runs.

Only arm64 needs this layer. x86-64 keeps this order in hardware.

## What is left

A long play session on iPhone with `BB_RECOMP_TSO=stack` before considering it as the default, and
keeping ordering only around the engine's synchronization for shared-memory scalar accesses (which
needs the generator's analysis, a safety case and a long play session, because a mistake here shows
up as rare corruption).
