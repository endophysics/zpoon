"""Capture the two Lean executables and typed SDK observer, outside the package.

Uses the already selected Lean modules (lake build redjubjub_history) and the
repository Rust toolchain. Build products stay local; raw streams and identities
are sufficient for detached reading, not substitutes for a rebuild.
"""

from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / 'lean'
PROBE = HERE / 'native'
CLIENT = ROOT / 'examples/public/RedJubjubClient.lean'
ARITHMETIC = HERE / 'Arithmetic.lean'
ROUTE = 'Zcash.Validation.Historical.RedJubjub.Route'
RED = 'Zcash.Primitives.RedJubjub'
HEX = 'Zcash.Runtime.LegacyIdentity.Sha256'
CARGO = ['cargo', 'build', '--locked', '--offline', '--release', '--message-format=json', '--target-dir']
THREADS = {'LEAN_NUM_THREADS': '3', 'CARGO_BUILD_JOBS': '3'}


def identity(path):
    with path.open('rb') as f:
        return {'bytes': os.fstat(f.fileno()).st_size, 'sha256': file_digest(f, 'sha256').hexdigest()}


def bytes_id(data):
    return {'bytes': len(data), 'sha256': sha256(data).hexdigest()}


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def source_id(paths):
    return {str(p.relative_to(ROOT)): identity(p) for p in paths}


def record(out, label, argv, *, cwd=LEAN, stdin=b'', products=None):
    # Keep unsuccessful invocations separate from the deliverable observations.
    args = list(map(str, argv))
    run = subprocess.run(args, cwd=cwd, input=stdin, capture_output=True, env=os.environ | THREADS)
    store = out / ('raw' if run.returncode == 0 else 'diagnostics')
    store.mkdir(exist_ok=True)
    streams = {'stdin': stdin, 'stdout': run.stdout, 'stderr': run.stderr}
    for name, data in streams.items():
        (store / f'{label}.{name}.raw').write_bytes(data)
    if run.returncode:
        sys.stderr.buffer.write(run.stdout + run.stderr)
        run.check_returncode()
    entry = {'command': args, 'cwd': str(cwd), 'exit': run.returncode,
             'streams': {k: bytes_id(v) for k, v in streams.items()},
             'products': {name: identity(p) for name, p in (products or {}).items()}}
    (store / (label + '.json')).write_bytes(wire(entry))
    return run.stdout


def sdk_sources(log):
    # Verify the unpacked inputs Cargo actually selected, not just version strings.
    lock = tomllib.loads((PROBE / 'Cargo.lock').read_text())
    checksums = {p['name'] + '-' + p['version']: p['checksum'] for p in lock['package'] if 'checksum' in p}
    packages = {}
    for line in log.splitlines():
        row = json.loads(line)
        if row['reason'] != 'compiler-artifact' or not row['package_id'].startswith('registry+'):
            continue
        package = Path(row['manifest_path']).parent
        if package.name in packages:
            continue
        registry = package.parents[2]
        crate = registry / 'cache' / package.parent.name / (package.name + '.crate')
        pin = identity(crate)
        if pin['sha256'] != checksums[package.name]:
            raise ValueError(f'wrong crate: {package.name}')
        files = {}
        with tarfile.open(crate, 'r:gz') as archive:
            for member in archive:
                if member.isdir():
                    continue
                if not member.isfile():
                    raise ValueError(f'indirect crate file: {member.name}')
                path = Path(member.name).relative_to(package.name)
                data = archive.extractfile(member).read()
                if (package / path).read_bytes() != data:
                    raise ValueError(f'changed registry file: {member.name}')
                files[str(path)] = bytes_id(data)
        packages[package.name] = {'crate': pin, 'files': files}
    # Cargo.lock also lists disabled optional features, e.g. ff/derive.
    # The reader checks the actual compiler-artifact set and enabled features.
    return packages


def build_sdk(out):
    target = out / 'build/sdk'
    executable = target / 'release/redjubjub-observe'
    cargo = Path(subprocess.check_output(['rustup', 'which', 'cargo'], cwd=PROBE, text=True).strip())
    rustc = Path(subprocess.check_output(['rustup', 'which', 'rustc'], cwd=PROBE, text=True).strip())
    for name, path in [('rustc', rustc), ('cargo', cargo)]:
        record(out, name, [path, '-Vv'], cwd=PROBE, products={name: path})
    log = record(out, 'sdk-build', [*CARGO, target], cwd=PROBE, products={'sdk': executable})
    (out / 'raw/sdk-sources.json').write_bytes(wire(sdk_sources(log)))


def lean_inputs():
    from lean_artifacts import PACKAGE_MODULES, PROJECT_MODULES, guard_project_roots, module_files
    from lean_header import private_imports
    guard_project_roots(LEAN)
    modules, links = {}, {}
    # Restrict linking to the selected import sets, excluding other binaries'
    # roots and any stale object lying elsewhere in the build tree.
    for top in (RED, ROUTE, HEX):
        links[top] = [line.removeprefix('import all ') for line in private_imports(LEAN, [top])]
        for name in links[top]:
            if name in modules:
                continue
            unit = Path(name.replace('.', '/'))
            owner = unit.parts[0]
            root = LEAN if owner in PROJECT_MODULES else LEAN / '.lake/packages' / PACKAGE_MODULES[owner]
            base = root / '.lake/build'
            olean = base / 'lib/lean' / unit.with_suffix('.olean')
            obj = base / 'ir' / unit.with_suffix('.c.o.export')
            relative = str(obj.relative_to(LEAN))
            files = module_files(olean) | {'.c.o.export': obj}
            modules[name] = {'object': relative, 'files': {s: identity(p) for s, p in files.items()}}
    return {'modules': modules, 'links': links}


def build_lean(out, label, source, imports, inputs):
    build = out / 'build'
    c = build / f'{label}.c'
    exe = build / label
    rsp = build / f'{label}.rsp'
    selected = sorted({name for top in imports for name in inputs['links'][top]})
    rsp.write_text(''.join(f'"{inputs["modules"][name]["object"]}"\n' for name in selected))
    record(out, label + '-lean', ['lake', 'env', 'lean', '-R', source.parent, '-c', c, source],
           products={'C': c, 'source': source})
    record(out, label + '-link', ['lake', 'env', 'leanc', '-O2', '-o', exe, c, '@' + str(rsp)],
           products={label: exe, 'C': c, 'objects': rsp})


def build_client(out):
    (out / 'build').mkdir(parents=True, exist_ok=True)
    (out / 'raw').mkdir(exist_ok=True)
    tools = subprocess.check_output(['lake', 'env', 'which', 'lean', 'leanc'], cwd=LEAN, text=True).splitlines()
    lean, leanc = map(Path, tools)
    lake = lean.with_name('lake')
    record(out, 'lean-version', ['lake', 'env', 'lean', '--version'],
           products={'lean': lean, 'leanc': leanc, 'lake': lake, 'clang': lean.with_name('clang')})
    host = {'architecture': platform.machine(), 'system': platform.system(), 'release': platform.release(),
            'python': sys.version, 'pythonExecutable': identity(Path(sys.executable)),
            'lakeLauncher': identity(Path(shutil.which('lake'))), 'env': THREADS}
    (out / 'raw/host.json').write_bytes(wire(host))
    inputs = lean_inputs()
    (out / 'raw/lean-inputs.json').write_bytes(wire(inputs))
    build_lean(out, 'client', CLIENT, (RED,), inputs)
    return inputs


def execute(out, requests):
    record(out, 'interpreted', ['lake', 'env', 'lean', '-R', CLIENT.parent, '--run', CLIENT], products={'source': CLIENT})
    for actor, binary in [('client', 'client'), ('arithmetic', 'arithmetic'), ('sdk', 'sdk/release/redjubjub-observe')]:
        executable = out / 'build' / binary
        record(out, actor, [executable], stdin=requests.get(actor, b''), products={actor: executable})
