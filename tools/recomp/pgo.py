#!/usr/bin/env python3
"""tools/recomp/pgo.py: Clang PGO profile merge and Mach-O -Wl,-order_file generator for librecomp.dylib.

Subcommands:
  pgo.py merge -o OUT.profdata INPUT.profraw [...] [--order-file OUT.order] [--min-count N] [--limit N]
      Merges one or more .profraw files (or directories containing *.profraw) using llvm-profdata,
      and optionally generates a Darwin Mach-O order file in the same run.

  pgo.py order IN.profdata -o OUT.order [--min-count N] [--limit N] [--prefix PREFIX] [--top N]
      Inspects IN.profdata via `llvm-profdata show --counts --all-functions`, ranks functions by
      descending total count, descending maximum count, then ascending name, and writes a
      Mach-O order file with leading `_`.

Works with both Clang IR PGO (-fprofile-generate) and Front-end PGO (-fprofile-instr-generate).
"""
import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys

VALID_SYMBOL_RE = re.compile(r'^[A-Za-z0-9_.$]+$')
BLOCK_COUNTS_RE = re.compile(r'^\s*Block counts:\s*\[([^\]]*)\]\s*$')
FUNC_COUNT_RE = re.compile(r'^\s*Function count:\s*(\d+)\s*$')
FUNC_HEADER_RE = re.compile(r'^  (\S.*):$')


def resolve_llvm_profdata(explicit=None):
    """Return command prefix list for llvm-profdata (explicit path, xcrun on macOS, or PATH)."""
    if explicit:
        return [explicit]
    env_tool = os.environ.get('LLVM_PROFDATA', '').strip()
    if env_tool:
        return [env_tool]
    if sys.platform == 'darwin' and shutil.which('xcrun'):
        check = subprocess.run(['xcrun', '--find', 'llvm-profdata'], capture_output=True, text=True)
        if check.returncode == 0 and check.stdout.strip():
            return ['xcrun', 'llvm-profdata']
    found = shutil.which('llvm-profdata')
    if found:
        return [found]
    sys.exit('pgo.py: llvm-profdata not found (install Xcode Command Line Tools or set LLVM_PROFDATA)')


def collect_profraw_inputs(inputs):
    """Expand files and directories into a deduplicated list of non-empty .profraw paths."""
    files = []
    for raw in inputs:
        p = pathlib.Path(raw)
        if p.is_dir():
            files.extend(sorted(p.glob('*.profraw')))
        elif p.is_file():
            files.append(p)
        else:
            sys.exit(f'pgo.py: profile input not found: {p}')
    # Deduplicate while preserving order.
    seen = set()
    unique = []
    for f in files:
        resolved = f.resolve()
        if resolved not in seen:
            seen.add(resolved)
            unique.append(f)
    if not unique:
        sys.exit('pgo.py: no .profraw files found in inputs')
    non_empty = [f for f in unique if f.stat().st_size > 0]
    if not non_empty:
        sys.exit('pgo.py: all .profraw inputs are empty (0 bytes) — check LLVM_PROFILE_FILE or exit flush')
    if len(non_empty) < len(unique):
        skipped = len(unique) - len(non_empty)
        print(f'pgo.py: skipping {skipped} empty .profraw file(s)', file=sys.stderr)
    return non_empty


def merge_profiles(inputs, output, tool_cmd, sparse=True):
    """Merge .profraw files into a single indexed .profdata file."""
    profraws = collect_profraw_inputs(inputs)
    out_path = pathlib.Path(output)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    cmd = [*tool_cmd, 'merge']
    if sparse:
        cmd.append('-sparse')
    cmd.extend(['-o', str(out_path), *[str(p) for p in profraws]])
    try:
        res = subprocess.run(cmd, capture_output=True, text=True)
    except OSError as exc:
        sys.exit(f'pgo.py: failed to run llvm-profdata ({cmd[0]}): {exc}')
    if res.returncode != 0:
        detail = (res.stderr or res.stdout).strip()
        sys.exit(f'pgo.py: llvm-profdata merge failed: {detail}')
    print(f'pgo.py: merged {len(profraws)} .profraw file(s) -> {out_path} ({out_path.stat().st_size} bytes)')
    return out_path


def parse_profdata_counts(show_stdout):
    """Parse `llvm-profdata show --counts --all-functions` output.

    Returns a list of (ir_name, max_count, total_count) tuples.
    Supports both IR PGO (`Block counts: [...]`) and Front-end PGO (`Function count: N`).
    """
    entries = []
    in_counters = False
    cur_name = None
    cur_max = 0
    cur_sum = 0

    def flush():
        nonlocal cur_name, cur_max, cur_sum
        if cur_name is not None:
            entries.append((cur_name, cur_max, cur_sum))
        cur_name = None
        cur_max = 0
        cur_sum = 0

    for line in show_stdout.splitlines():
        if not in_counters:
            if line.strip() == 'Counters:':
                in_counters = True
            continue
        if line and not line.startswith(' '):
            # Summary footer starts at column 0 (e.g. "Instrumentation level: ...").
            flush()
            break
        m_hdr = FUNC_HEADER_RE.match(line)
        if m_hdr and not line.startswith('    '):
            flush()
            cur_name = m_hdr.group(1).strip()
            continue
        if cur_name is None:
            continue
        m_fc = FUNC_COUNT_RE.match(line)
        if m_fc:
            val = int(m_fc.group(1))
            if val > cur_max:
                cur_max = val
            cur_sum += val
            continue
        m_bc = BLOCK_COUNTS_RE.match(line)
        if m_bc:
            raw_nums = m_bc.group(1).strip()
            if raw_nums:
                vals = [int(tok.strip()) for tok in raw_nums.split(',') if tok.strip()]
                if vals:
                    local_max = max(vals)
                    if local_max > cur_max:
                        cur_max = local_max
                    cur_sum += sum(vals)
    flush()
    return entries


def generate_order_file(profdata, output, tool_cmd, min_count=1, limit=0, prefix='', top=20):
    """Generate a Darwin Mach-O -Wl,-order_file from an indexed .profdata file."""
    prof_path = pathlib.Path(profdata)
    if not prof_path.is_file():
        sys.exit(f'pgo.py: profdata file not found: {prof_path}')

    cmd = [*tool_cmd, 'show', '--counts', '--all-functions', str(prof_path)]
    try:
        res = subprocess.run(cmd, capture_output=True, text=True)
    except OSError as exc:
        sys.exit(f'pgo.py: failed to run llvm-profdata ({cmd[0]}): {exc}')
    if res.returncode != 0:
        detail = (res.stderr or res.stdout).strip()
        sys.exit(f'pgo.py: llvm-profdata show failed: {detail}')

    parsed = parse_profdata_counts(res.stdout)
    # Aggregate by symbol name in case the same symbol appears multiple times.
    by_name = {}
    skipped_invalid = 0
    skipped_zero = 0
    for name, max_c, sum_c in parsed:
        if max_c < min_count:
            skipped_zero += 1
            continue
        # Skip static/local functions formatted as "file.c:func" or malformed names.
        if ':' in name or not VALID_SYMBOL_RE.match(name):
            skipped_invalid += 1
            continue
        if prefix and not name.startswith(prefix):
            continue
        prev = by_name.get(name)
        if prev is None:
            by_name[name] = (max_c, sum_c)
        else:
            by_name[name] = (max(prev[0], max_c), prev[1] + sum_c)

    ranked = sorted(by_name.items(), key=lambda kv: (-kv[1][1], -kv[1][0], kv[0]))
    if limit > 0:
        ranked = ranked[:limit]
    if not ranked:
        sys.exit(
            f'pgo.py: no hot symbols matched (parsed={len(parsed)}, '
            f'skipped<{min_count}={skipped_zero}, local/invalid={skipped_invalid}, prefix={prefix!r})'
        )

    out_path = pathlib.Path(output)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    # Darwin Mach-O C symbols carry one leading underscore in addition to the LLVM IR name.
    lines = [f'_{name}\n' for name, _ in ranked]
    out_path.write_text(''.join(lines), encoding='utf-8')

    print(
        f'pgo.py: wrote {len(ranked)} hot symbols to {out_path} '
        f'(from {len(parsed)} profiled functions; skipped {skipped_zero} <{min_count}, '
        f'{skipped_invalid} local/invalid)'
    )
    if top > 0 and ranked:
        print(f'Top {min(top, len(ranked))} hot functions:')
        for rank, (name, (max_c, sum_c)) in enumerate(ranked[:top], 1):
            print(f'  {rank:3d}. _{name:<28s} max={max_c:<14d} sum={sum_c}')
    return ranked


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--llvm-profdata', help='explicit path to llvm-profdata binary')
    sub = parser.add_subparsers(dest='cmd', required=True)

    p_merge = sub.add_parser('merge', help='merge .profraw files into .profdata (and optional order file)')
    p_merge.add_argument('inputs', nargs='+', help='.profraw files or directories containing *.profraw')
    p_merge.add_argument('-o', '--output', required=True, help='output .profdata path')
    p_merge.add_argument('--no-sparse', action='store_true', help='disable -sparse when merging')
    p_merge.add_argument('--order-file', help='also generate a Mach-O order file at this path')
    p_merge.add_argument('--min-count', type=int, default=1, help='minimum max execution count (default: 1)')
    p_merge.add_argument('--limit', type=int, default=0, help='max symbols in order file (0 = all hot)')
    p_merge.add_argument('--prefix', default='', help='only include IR names starting with PREFIX')
    p_merge.add_argument('--top', type=int, default=20, help='print top N hot functions (default: 20)')

    p_order = sub.add_parser('order', help='generate a Mach-O -Wl,-order_file from a .profdata file')
    p_order.add_argument('profdata', help='input .profdata path')
    p_order.add_argument('-o', '--output', required=True, help='output order file path')
    p_order.add_argument('--min-count', type=int, default=1, help='minimum max execution count (default: 1)')
    p_order.add_argument('--limit', type=int, default=0, help='max symbols in order file (0 = all hot)')
    p_order.add_argument('--prefix', default='', help='only include IR names starting with PREFIX')
    p_order.add_argument('--top', type=int, default=20, help='print top N hot functions (default: 20)')

    args = parser.parse_args(argv)
    tool_cmd = resolve_llvm_profdata(args.llvm_profdata)

    if args.cmd == 'merge':
        profdata = merge_profiles(args.inputs, args.output, tool_cmd, sparse=not args.no_sparse)
        if args.order_file:
            generate_order_file(
                profdata, args.order_file, tool_cmd,
                min_count=args.min_count, limit=args.limit, prefix=args.prefix, top=args.top,
            )
    elif args.cmd == 'order':
        generate_order_file(
            args.profdata, args.output, tool_cmd,
            min_count=args.min_count, limit=args.limit, prefix=args.prefix, top=args.top,
        )


if __name__ == '__main__':
    main()
