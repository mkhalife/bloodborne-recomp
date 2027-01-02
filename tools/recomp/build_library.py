#!/usr/bin/env python3
"""tools/recomp/build_library.py: the recompiled library (librecomp.dylib) from a player's own game,
in one run that a launcher can follow and resume (docs/RECOMPILATION.md, "Building the library").

  build_library.py --game GAME_DIR --work WORK_DIR --toolchain LLVM_DIR [--jobs N] [--keep]
  build_library.py --version     the recompiler version this kit builds with (a library records it)
  build_library.py --api         the library interface version (BB_RECOMP_API_VERSION): a library of
                                 another recompiler version but this interface still loads

GAME_DIR holds eboot.bin (1.09). LLVM_DIR is an LLVM release (bin/clang, bin/ld64.lld,
lib/clang/<major>/include): normal and PGO `use` builds use no Xcode and no macOS SDK; opt-in
BB_RECOMP_PGO=generate also needs libclang_rt.profile_osx.a (falling back to Xcode's runtime when
the stripped toolchain omits it — profile format must match). WORK_DIR receives librecomp.dylib and
library.json (what it was built from). Objects stay in WORK_DIR/build/obj (or obj-pgo-gen /
obj-pgo-use for BB_RECOMP_PGO=generate|use), each with the fingerprint of the C it came from
(comments left out, so the annotations' names do not count): the next build, after an interrupted
run or with another recompiler, compiles only the files whose C changed. Optional env vars:
BB_RECOMP_PGO, BB_RECOMP_PGO_DATA, BB_RECOMP_PGO_DIR, BB_RECOMP_ORDER_FILE. The generated C is
deleted once the library is linked (--keep keeps it). It is the game's code, as are the objects:
neither leaves the player's machine.

Progress: one JSON object a line on stdout ({"event": "step", "step": ...}, {"event": "compile",
"done": n, "total": m}, {"event": "done", ...}, or {"event": "error", "message": ...} and exit 1).

Runs from a checkout (out/recomp/scan and bbrecomp from ./build.sh, bbcpu's src/ beside it and deps/include) or from
an app's kit (KIT/bin, KIT/include, KIT/sdkless, KIT/annotations, KIT/tools with this script,
KIT/VERSION)."""
import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import pathlib
import platform

# Bump when codegen semantics change in a checkout without a new git commit.
CODEGEN_SALT = 'tso-phase4-ymm-v16-spillband-novec'
import re
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
FORMAT = 1
# What the library may leave to the game process: the C library's memory functions and the
# compiler's 128-bit division helpers, all in libSystem, which the game has loaded.
ALLOWED_UNDEFINED = ['_memcpy', '_memset', '_memmove', '___divti3', '___udivti3', '___modti3', '___umodti3']
# The generator's flags (recomp.sh), without an SDK: clang's own headers, stand-ins for the four the
# runtime's headers include, and built-ins kept on (-ffreestanding turns them off: 32% more code,
# frames 60% slower).
TARGET_ARCH = os.environ.get('BB_ARCH', platform.machine())
TARGET = f"--target={TARGET_ARCH}-apple-macos15"


def detect_mac_cpu_flags():
    if sys.platform != 'darwin' or TARGET_ARCH != 'arm64':
        return []
    override = os.environ.get('BB_MAC_CPU', '').strip()
    if override == 'none':
        return []
    if override:
        return [f'-mcpu={override}']

    def sysctl_str(name):
        try:
            return subprocess.check_output(['sysctl', '-n', name], text=True, stderr=subprocess.DEVNULL).strip()
        except (OSError, subprocess.CalledProcessError):
            return ''

    if sysctl_str('hw.optional.arm.FEAT_LRCPC2') != '1':
        return []
    sme = sysctl_str('hw.optional.arm.FEAT_SME')
    brand = sysctl_str('machdep.cpu.brand_string')
    if sme == '1' or re.match(r'^Apple M([2-9]|[1-9][0-9])\b', brand):
        return ['-mcpu=apple-m2']
    return []


CFLAGS = [TARGET, *detect_mac_cpu_flags(), '-O2', '-std=gnu11', '-ffp-contract=off', '-fno-strict-aliasing',
          '-fvisibility=hidden', '-fno-stack-protector', '-nostdinc', '-w']
PGO_FLUSH_SRC = (
    'extern int __llvm_profile_write_file(void);\n'
    '__attribute__((visibility("default"))) int bb_recomp_pgo_write_file(void) {\n'
    '    return __llvm_profile_write_file();\n'
    '}\n'
)


def pgo_config():
    """Read opt-in Clang PGO and Mach-O order-file settings from environment variables."""
    mode = os.environ.get('BB_RECOMP_PGO', '').strip().lower()
    data_env = os.environ.get('BB_RECOMP_PGO_DATA', '').strip()
    dir_env = os.environ.get('BB_RECOMP_PGO_DIR', '').strip()
    order_env = os.environ.get('BB_RECOMP_ORDER_FILE', '').strip()

    if mode == '':
        mode = 'use' if data_env else ''
    elif mode in ('0', 'off', 'none'):
        mode = ''
    elif mode not in ('generate', 'use'):
        fail(f'Invalid BB_RECOMP_PGO={mode!r} (expected generate, use, or unset).')

    pgo_dir = ''
    if mode == 'generate' and dir_env:
        pgo_dir = str(pathlib.Path(dir_env).expanduser().resolve())

    data_path, data_sha = None, ''
    if mode == 'use':
        if not data_env:
            fail('BB_RECOMP_PGO=use requires BB_RECOMP_PGO_DATA=<path/to/profile.profdata>.')
        data_path = pathlib.Path(data_env).expanduser().resolve()
        if not data_path.is_file():
            fail(f'BB_RECOMP_PGO_DATA not found: {data_path}')
        data_sha = sha256(data_path)

    order_path, order_sha = None, ''
    if order_env:
        order_path = pathlib.Path(order_env).expanduser().resolve()
        if not order_path.is_file():
            fail(f'BB_RECOMP_ORDER_FILE not found: {order_path}')
        order_sha = sha256(order_path)

    return {
        'mode': mode,
        'pgo_dir': pgo_dir,
        'data_path': data_path,
        'data_sha256': data_sha,
        'order_path': order_path,
        'order_sha256': order_sha,
    }


def find_profile_runtime(clang, resource):
    """Locate libclang_rt.profile_osx.a for BB_RECOMP_PGO=generate linking."""
    candidates = [resource.parent / 'lib' / 'darwin' / 'libclang_rt.profile_osx.a']
    for cmd in ([str(clang), '--print-file-name=libclang_rt.profile_osx.a'],
                ['xcrun', 'clang', '--print-file-name=libclang_rt.profile_osx.a']):
        try:
            out = subprocess.check_output(cmd, text=True, stderr=subprocess.DEVNULL).strip()
        except (OSError, subprocess.CalledProcessError):
            continue
        if out and out != 'libclang_rt.profile_osx.a':
            candidates.append(pathlib.Path(out))
    for path in candidates:
        if path.is_file():
            return path
    fail('BB_RECOMP_PGO=generate requires libclang_rt.profile_osx.a (not found in --toolchain or Xcode).')


def emit(event, **fields):
    print(json.dumps({'event': event, **fields}), flush=True)


def fail(message):
    emit('error', message=message)
    sys.exit(1)


class Kit:
    """Where the tools and headers are: an app's kit, or this checkout."""

    def __init__(self):
        kit = HERE.parent
        if (kit / 'bin' / 'bbrecomp').exists():
            self.bin, self.include, self.sdkless = kit / 'bin', [kit / 'include'], kit / 'sdkless'
            self.annotations = kit / 'annotations' / 'functions.tsv'
            self.live_sites = kit / 'live_sites.tsv' if (kit / 'live_sites.tsv').exists() else None
            self.version = (kit / 'VERSION').read_text().strip()
        else:
            repo = HERE.parent.parent
            self.bin, self.include, self.sdkless = repo / 'out' / 'recomp', [repo.parent / 'bbcpu' / 'src', repo / 'deps' / 'include'], HERE / 'sdkless'
            self.annotations = repo / 'annotations' / 'functions.tsv'
            def_file = repo.parent / 'gpu' / 'shim' / 'bbport_live_sites.def'
            gen_script = repo.parent / 'tools' / 'live_sites.py'
            self.live_sites = (gen_script, def_file) if gen_script.exists() and def_file.exists() else None
            try:
                self.version = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
            except (OSError, subprocess.CalledProcessError):
                self.version = 'unknown'
        for tool in ('scan', 'bbrecomp'):
            if not (self.bin / tool).exists():
                fail(f'{self.bin / tool} is missing (./build.sh builds it).')
        if not self.annotations.exists():
            fail(f'{self.annotations} is missing.')
        self.api = None
        for root in self.include:
            header = root / 'recomp' / 'rc.h'
            if header.exists():
                found = re.search(r'#define\s+BB_RECOMP_API_VERSION\s+(\d+)', header.read_text())
                self.api = int(found.group(1)) if found else None
                break


def sha256(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            digest.update(chunk)
    return digest.hexdigest()


def run(command, step, **kwargs):
    result = subprocess.run([str(c) for c in command], capture_output=True, text=True, **kwargs)
    if result.returncode:
        tail = (result.stderr or result.stdout).strip().splitlines()[-5:]
        fail(f'{step} failed: ' + ' | '.join(tail))
    return result


def toolchain(root):
    clang, lld = root / 'bin' / 'clang', root / 'bin' / 'ld64.lld'
    resource = sorted((root / 'lib' / 'clang').glob('*/include'))
    if not clang.exists() or not lld.exists() or not resource:
        fail(f'{root} is not an LLVM toolchain (bin/clang, bin/ld64.lld, lib/clang/<version>/include).')
    return clang, resource[-1]


def prepare(kit, game, build, key):
    """The executable, the function list and the generated C, unless the last run made them from
    the same executable and recompiler."""
    stamp = build / 'prepared.json'
    if stamp.exists() and json.loads(stamp.read_text()) == key and any(build.glob('gen/recomp*.c')):
        return
    for sub in ('scan', 'gen'):  # obj stays: its fingerprints say which objects are still right
        shutil.rmtree(build / sub, ignore_errors=True)
        (build / sub).mkdir(parents=True)
    (build / 'obj').mkdir(exist_ok=True)
    py = [sys.executable]
    tools = HERE
    # Each task as it starts (the launcher shows it), with what it found once known.
    emit('step', step='extract', task='executable')
    run(py + [tools / 'ps4elf.py', game / 'eboot.bin', build / 'eboot.elf'], 'Reading the executable')
    emit('step', step='extract', task='pointers')
    run(py + [tools / 'pointers.py', game / 'eboot.bin', build / 'scan' / 'pointers.txt'], 'Finding code pointers')
    emit('step', step='scan', task='functions')
    run([kit.bin / 'scan', build / 'eboot.elf', build / 'scan', build / 'scan' / 'pointers.txt'], 'Finding functions')
    functions = build / 'scan' / 'functions.tsv'
    offsets = [line.split('\t', 1)[0] for line in functions.read_text().splitlines()[1:] if line.strip()]
    emit('step', step='scan', task='imports', functions=len(offsets))
    run(py + [tools / 'imports.py', game / 'eboot.bin', build / 'scan'], 'Naming imports')
    emit('step', step='scan', task='modules')
    modules = run(py + [tools / 'modules.py', game, build / 'eboot.elf', build / 'scan', build / 'image.elf'],
                  'Reading the modules', env={**os.environ, 'BB_SCAN': str(kit.bin / 'scan')})
    offsets += modules.stdout.split()
    (build / 'scan' / 'all.txt').write_text('\n'.join(offsets) + '\n')
    emit('step', step='generate', functions=len(offsets))
    gen_env = {**os.environ, 'BB_JIT': '0', 'BB_RECOMP_ANNOTATIONS': str(kit.annotations)}
    if isinstance(kit.live_sites, tuple):
        live_sites_tsv = build / 'scan' / 'live_sites.tsv'
        run(py + [kit.live_sites[0], kit.live_sites[1], '-o', live_sites_tsv], 'Listing live sites')
        gen_env['BB_RECOMP_LIVE_SITES'] = str(live_sites_tsv)
    elif kit.live_sites:
        gen_env['BB_RECOMP_LIVE_SITES'] = str(kit.live_sites)
    run([kit.bin / 'bbrecomp', build / 'image.elf', functions, build / 'gen' / 'recomp.c', '@' + str(build / 'scan' / 'all.txt')],
        'Generating C', env=gen_env)
    stamp.write_text(json.dumps(key))


COMMENT = re.compile(r'/\*.*?\*/', re.S)


def fingerprint(source, salt):
    """The C a file compiles, without its comments (annotation names, offsets), with the compiler
    and its flags: equal fingerprints give the same object."""
    digest = hashlib.sha256(salt.encode())
    digest.update(COMMENT.sub('', source.read_text(errors='replace')).encode())
    return digest.hexdigest()


def compile_all(kit, clang, resource, build, jobs, compiler, pgo):
    sources = sorted(build.glob('gen/recomp*.c'))
    obj_name = {'': 'obj', 'generate': 'obj-pgo-gen', 'use': 'obj-pgo-use'}[pgo['mode']]
    obj = build / obj_name
    obj.mkdir(parents=True, exist_ok=True)
    for leftover in obj.glob('*.tmp'):  # from an interrupted compile
        leftover.unlink()
    for leftover in obj.glob('*.o-*'):
        leftover.unlink()
    target = {source: obj / (source.name + '.o') for source in sources}
    wanted = {path.name for path in target.values()}
    if pgo['mode'] == 'generate':
        wanted.add('pgo_flush.o')
    for stale in obj.glob('*.o'):  # files the generator no longer writes
        if stale.name not in wanted:
            stale.unlink()
            stale.with_suffix('.fp').unlink(missing_ok=True)
    extra_cflags = []
    salt_parts = [compiler, ' '.join(map(str, CFLAGS))]
    if pgo['mode'] == 'generate':
        # Avoid exponential recursion in LLVM PGOCounterPromoter::getMaxNumOfPromotionsInLoop.
        extra_cflags.extend(['-mllvm', '-do-counter-promotion=false'])
        extra_cflags.append(f"-fprofile-generate={pgo['pgo_dir']}" if pgo['pgo_dir'] else '-fprofile-generate')
        salt_parts.append('pgo=generate:counter-promotion=0:' + pgo['pgo_dir'])
    elif pgo['mode'] == 'use':
        extra_cflags.extend([
            f"-fprofile-use={pgo['data_path']}",
            '-Wno-profile-instr-out-of-date',
            '-Wno-profile-instr-unprofiled',
        ])
        salt_parts.append('pgo=use:' + pgo['data_sha256'])
    flags = CFLAGS + extra_cflags + ['-isystem', resource, '-isystem', kit.sdkless] + [f'-I{p}' for p in kit.include]
    salt = '\n'.join(salt_parts)
    prints = {source: fingerprint(source, salt) for source in sources}

    def current(source):
        stamp = target[source].with_suffix('.fp')
        return target[source].exists() and stamp.exists() and stamp.read_text() == prints[source]

    todo = [s for s in sources if not current(s)]
    done = len(sources) - len(todo)
    emit('compile', done=done, total=len(sources), reused=done)

    def one(source):
        partial = target[source].with_suffix('.o-partial')
        result = subprocess.run([str(clang), *map(str, flags), '-c', str(source), '-o', str(partial)], capture_output=True, text=True)
        if result.returncode:
            return source, result.stderr.strip().splitlines()[-3:]
        partial.rename(target[source])
        target[source].with_suffix('.fp').write_text(prints[source])
        return source, None

    # Counted as each file finishes: pool.map gives results in submission order, so one large file
    # held the count back while the files after it were done (the launcher showed 9 of 383 with 43
    # compiled).
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for future in concurrent.futures.as_completed([pool.submit(one, s) for s in todo]):
            source, error = future.result()
            if error:
                fail(f'Compiling {source.name} failed: ' + ' | '.join(error))
            done += 1
            emit('compile', done=done, total=len(sources))
    objects = [target[s] for s in sources]
    if pgo['mode'] == 'generate':
        flush_c = obj / 'pgo_flush.c'
        flush_o = obj / 'pgo_flush.o'
        flush_c.write_text(PGO_FLUSH_SRC)
        run([clang, *CFLAGS, '-c', flush_c, '-o', flush_o], 'Compiling PGO flush helper')
        objects.append(flush_o)
    return objects


def link(clang, resource, objects, out, pgo):
    emit('step', step='link')
    partial = out.with_suffix('.dylib-partial')
    link_args = [clang, TARGET, '-dynamiclib', '-fuse-ld=lld', '-nostdlib']
    if pgo['mode'] == 'generate':
        profile_rt = find_profile_runtime(clang, resource)
        link_args.extend(['-Wl,-undefined,dynamic_lookup'])
    else:
        allowed = [arg for symbol in ALLOWED_UNDEFINED for arg in ('-Wl,-U,' + symbol,)]
        link_args.extend(['-Wl,-undefined,error', *allowed])
    if pgo['order_path']:
        link_args.extend(['-Xlinker', '-order_file', '-Xlinker', pgo['order_path']])
    link_args.extend(['-install_name', '@rpath/librecomp.dylib', *objects])
    if pgo['mode'] == 'generate':
        link_args.append(profile_rt)
    link_args.extend(['-o', partial])
    run(link_args, 'Linking')
    partial.rename(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--version', action='store_true')
    parser.add_argument('--api', action='store_true')
    parser.add_argument('--game', type=pathlib.Path)
    parser.add_argument('--work', type=pathlib.Path)
    parser.add_argument('--toolchain', type=pathlib.Path)
    parser.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 2) - 2))
    parser.add_argument('--keep', action='store_true', help='keep the generated C and objects')
    args = parser.parse_args()
    started = time.monotonic()
    kit = Kit()
    if args.version:
        print(kit.version)
        return
    if args.api:
        print(kit.api if kit.api is not None else 'unknown')
        return
    if not (args.game and args.work and args.toolchain):
        parser.error('--game, --work and --toolchain are required')
    if not (args.game / 'eboot.bin').exists():
        fail(f'No eboot.bin in {args.game}.')
    clang, resource = toolchain(args.toolchain)
    build = args.work / 'build'
    build.mkdir(parents=True, exist_ok=True)
    emit('step', step='check')
    if isinstance(kit.live_sites, tuple):
        live_sites_sha = sha256(kit.live_sites[1])
        live_sites_script_sha = sha256(kit.live_sites[0])
    elif kit.live_sites:
        live_sites_sha = sha256(kit.live_sites)
        live_sites_script_sha = ''
    else:
        live_sites_sha = ''
        live_sites_script_sha = ''
    key = {'format': FORMAT, 'recomp': kit.version, 'eboot_sha256': sha256(args.game / 'eboot.bin'),
           'annotations_sha256': sha256(kit.annotations), 'live_sites_sha256': live_sites_sha,
           'live_sites_script_sha256': live_sites_script_sha,
           'dead_flags': os.environ.get('BB_RECOMP_DEAD_FLAGS', '1'),
           'tso': os.environ.get('BB_RECOMP_TSO') or 'strict',
           # Bump whenever codegen semantics change in an uncommitted checkout; object fingerprints
           # already hash the generated C directly.
           'codegen_salt': CODEGEN_SALT}
    pgo = pgo_config()
    if pgo['mode'] == 'generate':
        find_profile_runtime(clang, resource)
    prepare(kit, args.game, build, key)
    version = run([clang, '--version'], 'Reading the compiler version').stdout.splitlines()[0]
    objects = compile_all(kit, clang, resource, build, args.jobs, version, pgo)
    library = args.work / 'librecomp.dylib'
    link(clang, resource, objects, library, pgo)
    manifest = {**key, 'api': kit.api, 'functions': len((build / 'scan' / 'all.txt').read_text().split()),
                'compiler': version, 'built': datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),
                'seconds': round(time.monotonic() - started), 'size': library.stat().st_size}
    if pgo['mode']:
        manifest['pgo'] = pgo['mode']
        if pgo['data_sha256']:
            manifest['pgo_data_sha256'] = pgo['data_sha256']
        if pgo['pgo_dir']:
            manifest['pgo_dir'] = pgo['pgo_dir']
    if pgo['order_sha256']:
        manifest['order_file_sha256'] = pgo['order_sha256']
    (args.work / 'library.json').write_text(json.dumps(manifest, indent=1) + '\n')
    if not args.keep:  # the objects and their fingerprints stay for the next build
        for sub in ('gen', 'scan'):
            shutil.rmtree(build / sub, ignore_errors=True)
        for leftover in ('eboot.elf', 'image.elf', 'prepared.json'):
            (build / leftover).unlink(missing_ok=True)
    emit('done', library=str(library), **manifest)


if __name__ == '__main__':
    main()
