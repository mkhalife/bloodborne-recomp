#!/usr/bin/env bash
# tools/recomp/recomp.sh OFFSET... | --file LIST: recompiles game functions (image offsets) from out/eboot.elf
# into out/recomp/librecomp.$lib (docs/RECOMPILATION.md): tools/recomp/bbrecomp.c writes the C
# (out/recomp/gen/recomp*.c), clang compiles the files in parallel. The game loads it with
# BB_RECOMP_LIB; replay.sh --recomp checks it. Needs out/recomp/functions.tsv (tools/recomp/scan.c),
# plus calls.tsv and imports.tsv when a game directory with sce_module/{libc,libSceFios2}.prx is found.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
source tools/recomp/host.sh
D=${BB_DEPS:-deps}
G=out/recomp/gen
mkdir -p "$G"
offsets=("$@")
if [[ ${1:-} == --file ]]; then offsets=("@$2"); fi
clang "${arch[@]}" -O1 -g -std=gnu11 -Wall -I$D/include -I$BBCPU/src tools/recomp/bbrecomp.c $BBCPU/src/cpu/cpu.c \
    $BBCPU/src/cpu/decode.c $BBCPU/src/cpu/interp.c $BBCPU/src/cpu/interp_vec.c $BBCPU/src/cpu/interp_x87.c $BBCPU/src/cpu/jit_arm64.c \
    $BBCPU/src/cpu/record.c $BBCPU/src/cpu/native.c $BBCPU/src/cpu/recomp.c $BBCPU/src/cpu/hostcall.S $D/lib/libZydis.a \
    $D/lib/libZycore.a -o out/recomp/bbrecomp
# Generated into $G/new; only files whose C changed are compiled again (OPT: clang's -O level).
rm -rf out/recomp/gen/new; mkdir -p "$G/new"
# The project's names for functions, in comments (annotations/functions.tsv), and live-patched
# sites when the runtime provides tools/live_sites.py or BB_RECOMP_LIVE_SITES.
live_sites=${BB_RECOMP_LIVE_SITES-}
if [[ -z $live_sites && -f ../tools/live_sites.py && -f ../gpu/shim/bbport_live_sites.def ]]; then
    python3 ../tools/live_sites.py ../gpu/shim/bbport_live_sites.def -o out/recomp/live_sites.tsv
    live_sites=out/recomp/live_sites.tsv
fi
# Include the game's modules (libc.prx, libSceFios2.prx) when a game directory is available
# (BB_GAME, or a standard relative checkout path), matching build_library.py. Stage the TSV tables
# under out/recomp/modules_scan so repeated runs stay idempotent.
image=out/eboot.elf
funcs=out/recomp/functions.tsv
game=${BB_GAME-}
if [[ -z $game ]]; then
    for cand in ../../game ../../../game; do
        if [[ -f $cand/sce_module/libc.prx && -f $cand/sce_module/libSceFios2.prx ]]; then
            game=$cand; break
        fi
    done
fi
if [[ -n $game && -f $game/sce_module/libc.prx && -f $game/sce_module/libSceFios2.prx ]]; then
  if [[ ! -f out/recomp/calls.tsv || ! -f out/recomp/imports.tsv ]]; then
    [[ -n ${BB_GAME-} ]] && echo "recomp.sh: warning: missing out/recomp/calls.tsv or imports.tsv; skipping PRX modules" >&2
  else
    [[ -x out/recomp/scan ]] || clang "${arch[@]}" -O2 -std=gnu11 -Wall -I$D/include tools/recomp/scan.c \
        $D/lib/libZydis.a $D/lib/libZycore.a -o out/recomp/scan
    mscan=out/recomp/modules_scan
    rm -rf out/recomp/modules_scan; mkdir -p "$mscan"
    cp out/recomp/functions.tsv out/recomp/calls.tsv out/recomp/imports.tsv "$mscan/"
    BB_SCAN=out/recomp/scan python3 tools/recomp/modules.py "$game" out/eboot.elf "$mscan" out/recomp/image.elf > "$mscan/offsets.txt"
    image=out/recomp/image.elf
    funcs=$mscan/functions.tsv
    if [[ ${1:-} == --file ]]; then
        { cat "$2"; echo; cat "$mscan/offsets.txt"; } > "$mscan/all.txt"
        offsets=("@$mscan/all.txt")
    fi
  fi
fi
BB_JIT=0 BB_RECOMP_ANNOTATIONS=${BB_RECOMP_ANNOTATIONS-annotations/functions.tsv} BB_RECOMP_LIVE_SITES=$live_sites out/recomp/bbrecomp "$image" "$funcs" "$G/new/recomp.c" "${offsets[@]}"
for f in "$G"/recomp*.c; do [[ -e $f ]] && [[ ! -e $G/new/$(basename "$f") ]] && rm -f "$f" "$f.o"; done
changed=()
for f in "$G"/new/recomp*.c; do
    old=$G/$(basename "$f")
    if cmp -s "$f" "$old" && [[ -e $old.o && $old.o -nt $old ]]; then continue; fi
    mv "$f" "$old"; changed+=("$old")
done
echo "${#changed[@]} files to compile"
# Floating point as on x86: no fused multiply-add.
printf '%s\n' "${changed[@]}" | grep . | xargs -P "$jobs" -I{} clang "${arch[@]}" -O${OPT:-2} -g -std=gnu11 \
    -Wall -Wno-unused-label -Wno-unused-variable -ffp-contract=off -fno-strict-aliasing -fvisibility=hidden \
    -I$D/include -I$BBCPU/src -c {} -o {}.o || true
for f in "${changed[@]}"; do [[ -e $f.o && $f.o -nt $f ]] || { echo "failed: $f"; exit 1; }; done
clang "${arch[@]}" "${shared[@]}" "$G"/recomp*.o -o out/recomp/librecomp.$lib
echo "out/recomp/librecomp.$lib"
