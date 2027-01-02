#!/usr/bin/env bash
# tools/recomp/recomp.sh OFFSET... | --file LIST: recompiles game functions (image offsets) from out/eboot.elf
# into out/recomp/librecomp.$lib (or BB_RECOMP_OUT; docs/RECOMPILATION.md): tools/recomp/bbrecomp.c
# writes the C (out/recomp/gen/recomp*.c), clang compiles the files in parallel. The game loads it
# with BB_RECOMP_LIB; replay.sh --recomp checks it. Needs out/recomp/functions.tsv
# (tools/recomp/scan.c), plus calls.tsv and imports.tsv when a game directory with
# sce_module/{libc,libSceFios2}.prx is found. Optional PGO/ordering: BB_RECOMP_PGO=generate|use,
# BB_RECOMP_PGO_DATA, BB_RECOMP_PGO_DIR, BB_RECOMP_ORDER_FILE.
set -euo pipefail
# Resolve optional caller-supplied paths before changing working directory.
resolve_path() {
    python3 -c 'import os, sys; print(os.path.abspath(os.path.expanduser(sys.argv[1])))' "$1"
}
pgo_mode=${BB_RECOMP_PGO:-}
pgo_data=${BB_RECOMP_PGO_DATA:-}
pgo_dir=${BB_RECOMP_PGO_DIR:-}
order_file=${BB_RECOMP_ORDER_FILE:-}
out_lib=${BB_RECOMP_OUT:-}
if [[ -z $pgo_mode && -n $pgo_data ]]; then pgo_mode=use; fi
case "$pgo_mode" in
    ''|0|off|none) pgo_mode='' ;;
    generate|use) ;;
    *) echo "recomp.sh: invalid BB_RECOMP_PGO=$pgo_mode (expected generate, use, or unset)" >&2; exit 1 ;;
esac
if [[ $pgo_mode == use ]]; then
    [[ -n $pgo_data ]] || { echo "recomp.sh: BB_RECOMP_PGO=use requires BB_RECOMP_PGO_DATA=<profdata>" >&2; exit 1; }
    pgo_data=$(resolve_path "$pgo_data")
    [[ -f $pgo_data ]] || { echo "recomp.sh: BB_RECOMP_PGO_DATA not found: $pgo_data" >&2; exit 1; }
fi
if [[ -n $pgo_dir ]]; then pgo_dir=$(resolve_path "$pgo_dir"); fi
if [[ -n $order_file ]]; then
    order_file=$(resolve_path "$order_file")
    [[ -f $order_file ]] || { echo "recomp.sh: BB_RECOMP_ORDER_FILE not found: $order_file" >&2; exit 1; }
fi
if [[ -n $out_lib ]]; then out_lib=$(resolve_path "$out_lib"); fi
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
# Keep default builds in $G (recomp*.c.o); isolate PGO object dirs so profiled and unprofiled .o
# files never mix across incremental runs.
pgo_cflags=()
pgo_ldflags=()
mac_cpu_cflags=()
if [[ $(uname -s) == Darwin && ${BB_ARCH:-$(uname -m)} == arm64 ]]; then
    mac_cpu=${BB_MAC_CPU-}
    if [[ -z $mac_cpu ]]; then
        lrcpc2=$(sysctl -n hw.optional.arm.FEAT_LRCPC2 2>/dev/null || echo 0)
        sme=$(sysctl -n hw.optional.arm.FEAT_SME 2>/dev/null || echo 0)
        brand=$(sysctl -n machdep.cpu.brand_string 2>/dev/null || true)
        if [[ $lrcpc2 == 1 && ( $sme == 1 || $brand =~ ^Apple\ M([2-9]|[1-9][0-9]) ) ]]; then
            mac_cpu=apple-m2
        fi
    fi
    if [[ -n $mac_cpu && $mac_cpu != none ]]; then
        mac_cpu_cflags+=(-mcpu="$mac_cpu")
    fi
fi
obj_dir=$G
pgo_clang_ver=$(clang "${arch[@]+"${arch[@]}"}" --version | head -n 1)
if [[ $pgo_mode == generate ]]; then
    obj_dir=out/recomp/obj-pgo-gen
    mkdir -p "$obj_dir"
    # Disable PGO counter register promotion to avoid exponential recursion in LLVM's
    # PGOCounterPromoter::getMaxNumOfPromotionsInLoop on deeply nested recompiled loops.
    pgo_cflags+=(-mllvm -do-counter-promotion=false)
    if [[ -n $pgo_dir ]]; then
        pgo_cflags+=(-fprofile-generate="$pgo_dir")
        pgo_ldflags+=(-fprofile-generate="$pgo_dir")
    else
        pgo_cflags+=(-fprofile-generate)
        pgo_ldflags+=(-fprofile-generate)
    fi
    stamp="generate|O=${OPT:-2}|arch=${arch[*]-}|cpu=${mac_cpu_cflags[*]-}|cc=$pgo_clang_ver|dir=$pgo_dir|counter-promotion=0"
elif [[ $pgo_mode == use ]]; then
    obj_dir=out/recomp/obj-pgo-use
    mkdir -p "$obj_dir"
    pgo_cflags+=(-fprofile-use="$pgo_data" -Wno-profile-instr-out-of-date -Wno-profile-instr-unprofiled -Wno-backend-plugin)
    pgo_sha=$(shasum -a 256 "$pgo_data" | awk '{print $1}')
    stamp="use|O=${OPT:-2}|arch=${arch[*]-}|cpu=${mac_cpu_cflags[*]-}|cc=$pgo_clang_ver|sha=$pgo_sha"
fi
if [[ -n $pgo_mode ]]; then
    if [[ ! -f $obj_dir/.pgo_stamp || $(cat "$obj_dir/.pgo_stamp") != "$stamp" ]]; then
        rm -f "$obj_dir"/recomp*.c.o "$obj_dir"/pgo_flush.o
        printf '%s\n' "$stamp" > "$obj_dir/.pgo_stamp"
    fi
    for o in "$obj_dir"/recomp*.c.o; do
        [[ -e $o ]] || continue
        base=$(basename "$o" .o)
        [[ -e $G/new/$base ]] || rm -f "$o"
    done
fi
if [[ -n $order_file ]]; then
    if [[ $(uname -s) == Darwin ]]; then
        pgo_ldflags+=(-Xlinker -order_file -Xlinker "$order_file")
    else
        echo "recomp.sh: warning: BB_RECOMP_ORDER_FILE uses Mach-O -order_file (Darwin only); ignoring on $(uname -s)" >&2
    fi
fi
changed=()
for f in "$G"/new/recomp*.c; do
    base=$(basename "$f")
    old=$G/$base
    obj=$obj_dir/$base.o
    if cmp -s "$f" "$old"; then
        rm -f "$f"
        [[ -e $obj && $obj -nt $old && $obj -nt "$BBCPU/src/recomp/rc.h" && $obj -nt "$BBCPU/src/cpu/cpu.h" ]] || changed+=("$base")
        continue
    fi
    mv "$f" "$old"; changed+=("$base")
done
echo "${#changed[@]} files to compile"
# Floating point as on x86: no fused multiply-add.
if (( ${#changed[@]} > 0 )); then
    printf '%s\n' "${changed[@]}" | xargs -P "$jobs" -I{} clang "${arch[@]+"${arch[@]}"}" "${mac_cpu_cflags[@]+"${mac_cpu_cflags[@]}"}" -O${OPT:-2} -g -std=gnu11 \
        -Wall -Wno-unused-label -Wno-unused-variable -ffp-contract=off -fno-strict-aliasing -fno-stack-protector -fvisibility=hidden \
        "${pgo_cflags[@]+"${pgo_cflags[@]}"}" -I"$D/include" -I"$BBCPU/src" -c "$G/{}" -o "$obj_dir/{}.o" || true
    for base in "${changed[@]}"; do
        obj=$obj_dir/$base.o
        [[ -e $obj && $obj -nt $G/$base ]] || { echo "failed: $G/$base"; exit 1; }
    done
fi
extra_objs=()
if [[ $pgo_mode == generate ]]; then
    cat > "$obj_dir/pgo_flush.c" <<'EOF'
extern int __llvm_profile_write_file(void);
__attribute__((visibility("default"))) int bb_recomp_pgo_write_file(void) {
    return __llvm_profile_write_file();
}
EOF
    clang "${arch[@]+"${arch[@]}"}" -O2 -std=gnu11 -fvisibility=hidden -c "$obj_dir/pgo_flush.c" -o "$obj_dir/pgo_flush.o"
    extra_objs+=("$obj_dir/pgo_flush.o")
fi
out_lib=${out_lib:-out/recomp/librecomp.$lib}
mkdir -p "$(dirname "$out_lib")"
clang "${arch[@]+"${arch[@]}"}" "${shared[@]+"${shared[@]}"}" "${pgo_ldflags[@]+"${pgo_ldflags[@]}"}" "$obj_dir"/recomp*.c.o "${extra_objs[@]+"${extra_objs[@]}"}" -o "$out_lib"
echo "$out_lib"
