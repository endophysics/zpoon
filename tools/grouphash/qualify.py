"""Qualify byte-level Pallas GroupHash through the Lean worker and locked SDKs."""

import argparse
import hashlib
import os
from pathlib import Path, PurePosixPath
import platform
import posixpath
import re
import subprocess as sp
import sys
import tempfile

from . import cases as plan, compare as check, controls, reference as ref, sdk

if __package__ == 'tools.grouphash':
    from ..lean_artifacts import PACKAGE_MODULES, checked_lean_toolchain
    from ..lean_header import ModuleSources, imports_from, read_header
else:
    from lean_artifacts import PACKAGE_MODULES, checked_lean_toolchain
    from lean_header import ModuleSources, imports_from, read_header

PROTOCOL_LOCK = 'atlas/source/source.lock.json'
PROTOCOL_COMMIT = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
PROTOCOL_SHA = 'a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8'
CONTRACT = 'requirements/current-contract.json'
OBSERVER_MANIFEST = 'tools/grouphash/native/Cargo.toml'
OBSERVER_LOCK = 'tools/grouphash/native/Cargo.lock'
OBSERVER_BINARY = 'target/debug/grouphash-observer'
LEAN_EXE = 'lean/.lake/build/bin/grouphash_vectors'
LEAN_WORKER = 'Zcash.Runtime.Pallas.GroupHash'
# Observer launcher default, distinct from the project-wide Rust selection.
OBSERVER_RUST = '1.100.0'
SCHEMA = 'zpoon.grouphash.qualification.v1'
EXCLUDED = 'excluded; recorded by exact hash, size, file format and toolchain'
LANES = ('lean', 'sdk-tap', 'sdk-public')
SOURCE_FILES = (PROTOCOL_LOCK, CONTRACT, sdk.PRODUCTION_LOCK, '.cargo/config.toml',
                'rust-toolchain.toml', 'toolchains.lock.toml', 'lean/lean-toolchain', 'lean/lakefile.toml',
                'lean/lake-manifest.json', 'tools/zpoon.py', 'tools/lean_artifacts.py', 'tools/lean_header.py',
                *(f'tools/grouphash/{p}' for p in ('reference.py', 'cases.py', 'compare.py', 'sdk.py',
                                                   'controls.py', 'qualify.py', 'vectors.json',
                                                   'native/Cargo.toml', 'native/Cargo.lock',
                                                   'native/sdk_tap.rs', 'native/src/main.rs')))
EVIDENCE_FILES = tuple(sorted((
    'roster.jsonl', 'requests.jsonl', 'sdk-public.requests.jsonl', 'sdk-overlay.diff', 'comparison.json',
    *(f'sdk/{sdk.package_file(name)}' for name in sdk.PACKAGES),
    *(f'{lane}.{suffix}' for lane in LANES for suffix in ('stdout.jsonl', 'stderr', 'run.json')),
    *(f'{lane}.build.{suffix}' for lane in LANES[1:] for suffix in ('stdout', 'stderr', 'json')),
)))


def identity(path):
    return {'bytes': path.stat().st_size, 'sha256': sdk.digest(path)}


def host_command(argv, cwd):
    return sp.check_output(argv, cwd=cwd, text=True, timeout=15).strip()


def binary_identity(path, root):
    ref.require(path.is_file() and os.access(path, os.X_OK), f'worker is not executable: {path}')
    return {'path': str(path), 'format': host_command(['file', '-b', str(path)], root), **identity(path)}


def command(argv, cwd, out, err, *, timeout, stdin=None, env=None):
    try:
        with out.open('wb') as stdout, err.open('wb') as stderr:
            def run(source):
                return sp.run(argv, cwd=cwd, stdin=source, stdout=stdout, stderr=stderr, timeout=timeout, env=env)
            if stdin is not None:
                with stdin.open('rb') as source:
                    proc = run(source)
            else:
                proc = run(sp.DEVNULL)
    except sp.TimeoutExpired as error:
        raise ValueError(f'{argv[0]} timed out; partial stdout and stderr are not semantic observations') from error
    record = {'command': list(map(str, argv)), 'cwd': str(cwd), 'exitCode': proc.returncode,
              'stdout': identity(out), 'stderr': identity(err)}
    if stdin is not None:
        record['stdin'] = identity(stdin)
    return record


def run_worker(lane, binary, root, evidence, requests, timeout, toolchain):
    before = binary_identity(binary, root)
    receipt = command([binary], root, evidence / f'{lane}.stdout.jsonl', evidence / f'{lane}.stderr',
                      timeout=timeout, stdin=requests)
    ref.require(before == binary_identity(binary, root), f'{lane} executable changed during execution')
    receipt.update(toolchain=toolchain, executable=before)
    (evidence / f'{lane}.run.json').write_bytes(check.wire(receipt))
    ref.require(receipt['exitCode'] == 0, f'{lane} did not complete; see {lane}.stderr (not a semantic rejection)')


def _observer_command(lane, root, work, selector):
    paths = [str(work / ('tap' if lane == 'sdk-tap' and name == 'pasta_curves' else 'original')
                 / sdk.package_stem(name)) for name in sdk.PACKAGES]
    argv = ['cargo', '+' + selector, 'build', '--offline', '--locked', '-j2',
            '--manifest-path', str(root / OBSERVER_MANIFEST), '--target-dir', str(work / 'target'),
            '--config', 'paths=' + check.wire(paths).decode().strip()]
    if lane == 'sdk-tap':
        argv.extend(('--features', 'sdk-tap'))
    return argv


def build_observer(lane, args, root, evidence, work, rust):
    argv = _observer_command(lane, root, work, args.rust_toolchain)
    env = dict(os.environ, CARGO_HOME=str(sdk.cargo_home(args.cargo_home)))
    receipt = command(argv, root, evidence / f'{lane}.build.stdout', evidence / f'{lane}.build.stderr',
                      timeout=args.timeout, env=env)
    receipt.update(toolchain=rust, cargoHome=env['CARGO_HOME'], lock=identity(root / OBSERVER_LOCK),
                   crateInputs={name: identity(evidence / 'sdk' / sdk.package_file(name)) for name in sdk.PACKAGES},
                   overlay=identity(evidence / 'sdk-overlay.diff') if lane == 'sdk-tap' else None)
    binary = work / OBSERVER_BINARY
    if receipt['exitCode'] == 0:
        receipt['executable'] = binary_identity(binary, root)
    (evidence / f'{lane}.build.json').write_bytes(check.wire(receipt))
    ref.require(receipt['exitCode'] == 0, f'{lane} build failed; see {lane}.build.stderr')
    return binary


def lean_source_paths(root):
    """Trace the worker's local/vendored source closure; external owners are Lake-pinned."""
    source = ModuleSources(root / 'lean', source_only=True)
    visited = set()
    pending = [LEAN_WORKER]
    while pending:
        module = pending.pop()
        if module not in visited:
            visited.add(module)
            if module.partition('.')[0] in PACKAGE_MODULES:
                continue
            path = source.locate(module)
            if path is not None:
                yield path.relative_to(root).as_posix()
                pending.extend(imports_from(read_header(path.read_text(encoding='utf-8')), module))


def inventory(root):
    src = check.decode((root / PROTOCOL_LOCK).read_bytes())
    ref.require((src['commit'], src['protocol_sha256']) == (PROTOCOL_COMMIT, PROTOCOL_SHA),
                'selected protocol section changed')
    sdk.locks(root / sdk.PRODUCTION_LOCK, root / OBSERVER_LOCK)
    return {path: identity(root / path) for path in (*SOURCE_FILES, *lean_source_paths(root))}


def suite(archives):
    vectors = sdk.upstream_vectors(archives)
    ledger = sdk.literal_ledger(archives)
    cases = plan.build(vectors, ledger)
    return vectors, ledger, cases, tuple(plan.public_cases(cases))


def comparison(evidence, vectors, ledger, cases, public):
    """The acceptance path does not trust a retained verdict or a row count."""
    check.require_roster(cases, (evidence / 'roster.jsonl').read_bytes())
    requests = (evidence / 'requests.jsonl').read_bytes()
    public_requests = (evidence / 'sdk-public.requests.jsonl').read_bytes()
    check.require_requests(cases, requests, 'lean/sdk-tap')
    check.require_requests(public, public_requests, 'sdk-public')
    expected = plan.expected(cases, ledger)
    lean_rows = check.compare_stream(cases, (evidence / 'lean.stdout.jsonl').read_bytes(), expected, ledger, 'lean')
    counts = {'lean': len(lean_rows)}
    for lane, selected in (('sdk-tap', cases), ('sdk-public', public)):
        counts[lane] = len(check.compare_stream(selected, (evidence / f'{lane}.stdout.jsonl').read_bytes(),
                                                expected, ledger, lane))
    challenged = controls.run(cases, lean_rows, expected, ledger)
    return {'schema': SCHEMA, 'status': 'matched', 'observations': counts,
            'fixedNames': list(ledger), 'componentCases': plan.mathematical_cases(vectors), 'controls': challenged,
            'scope': {'sdkPublic': 'original Pasta UTF-8 domain API, Orchard commitments and RedPallas roles, '
                                   'Sinsemilla commitment/hash domains, and SDK literal ledgers',
                      'sdkTap': 'locked Pasta XMD byte-domain adapter and private curve routines; lock unchanged',
                      'oversize': 'explicit worker admission check, not a proof of an SDK rejection variant',
                      'identity': 'direct component cancellation; no real hash preimage claimed',
                      'leanSources': 'worker local/vendored transitive imports and Lake/toolchain selections; '
                                     'olean dependency audit is separate',
                      'reordering': 'observational agreement, Lean proof/dependency audit required separately'}}


def run(args, root):
    sources = inventory(root)
    evidence = args.out.resolve()
    evidence.mkdir(parents=True)
    lean = (args.lean or root / LEAN_EXE).resolve()
    binary_identity(lean, root)
    sdk_archives = evidence / 'sdk'
    sdk.retain_archives(sdk_archives, sdk.cargo_home(args.cargo_home))
    vectors, ledger, cases, public = suite(sdk_archives)
    (evidence / 'roster.jsonl').write_bytes(check.jsonl(c.roster() for c in cases))
    requests, public_requests = evidence / 'requests.jsonl', evidence / 'sdk-public.requests.jsonl'
    requests.write_bytes(check.jsonl(c.request for c in cases))
    public_requests.write_bytes(check.jsonl(c.request for c in public))
    with tempfile.TemporaryDirectory(prefix='grouphash-native-') as name:
        work = Path(name)
        (evidence / 'sdk-overlay.diff').write_bytes(sdk.overlay(sdk_archives, work / 'tap'))
        original = work / 'original'
        for package in sdk.PACKAGES:
            with sdk.Archive(sdk_archives, package) as archive:
                archive.tar.extractall(original, filter='data')
        toolkit = '+' + args.rust_toolchain
        rust = {'cargo': host_command(['cargo', toolkit, '--version'], root),
                'rustc': host_command(['rustc', toolkit, '-vV'], root)}
        lean_toolchain = {'lean': host_command(['lean', '--version'], root / 'lean')}
        _lean_version(root, lean_toolchain)
        _rust_versions(rust, args.rust_toolchain)
        public_binary = build_observer('sdk-public', args, root, evidence, work, rust)
        run_worker('sdk-public', public_binary, root, evidence, public_requests, args.timeout, rust)
        tap_binary = build_observer('sdk-tap', args, root, evidence, work, rust)
        run_worker('sdk-tap', tap_binary, root, evidence, requests, args.timeout, rust)
        run_worker('lean', lean, root, evidence, requests, args.timeout, lean_toolchain)
    result = comparison(evidence, vectors, ledger, cases, public)
    (evidence / 'comparison.json').write_bytes(check.wire(result))
    ref.require(sources == inventory(root), 'qualification sources changed during run')
    actual_inventory = {name: identity(evidence / name) for name in EVIDENCE_FILES}
    manifest = {'schema': SCHEMA, 'source': sources, 'files': actual_inventory,
                'host': {'platform': platform.system(), 'machine': platform.machine()},
                'launcher': [sys.executable, *sys.argv],
                'executables': EXCLUDED}
    (evidence / 'evidence.json').write_bytes(check.wire(manifest))
    print(f"matched: {evidence / 'evidence.json'}")


def _keys(record, fields, label):
    ref.require(type(record) is dict and record.keys() == fields, f'{label}: malformed receipt')


def _text(value):
    return isinstance(value, str) and bool(value.strip()) and '\0' not in value


def _absolute(value, label):
    ref.require(_text(value), f'{label}: missing path')
    path = PurePosixPath(value)
    ref.require(path.anchor == '/' and str(path) == value and '..' not in path.parts,
                f'{label}: expected an absolute recorded path')
    return path


def _argv(value):
    return isinstance(value, list) and bool(value) and all(map(_text, value))


def _same_identity(actual, expected):
    return type(actual) is dict and type(actual.get('bytes')) is int and actual == expected


def _same_inventory(actual, expected):
    return (type(actual) is dict and actual.keys() == expected.keys() and
            all(_same_identity(actual[name], item) for name, item in expected.items()))


def _launcher(argv, cwd):
    where = 'native launcher'
    ref.require(_argv(argv) and len(argv) >= 4 and
                posixpath.normpath(cwd / argv[1]) == str(cwd / 'tools/zpoon.py'), f'{where}: wrong caller')
    options = argv[2:]
    if options[0] == '--expected-contract-digest':
        options = options[2:]
    elif options[0].startswith('--expected-contract-digest='):
        options = options[1:]
    ref.require(options[:2] == ['grouphash', 'run'], f'{where}: wrong action')
    parser = argparse.ArgumentParser(add_help=False, exit_on_error=False)
    parser.add_argument('--out')
    parser.add_argument('--timeout', type=int)
    parser.add_argument('--cargo-home')
    parser.add_argument('--lean')
    parser.add_argument('--rust-toolchain', default=OBSERVER_RUST)
    try:
        args, extra = parser.parse_known_args(options[2:])
    except argparse.ArgumentError as error:
        raise ValueError(f'{where}: {error}') from error
    ref.require(not extra and args.out is not None and
                re.fullmatch(r'[A-Za-z0-9_.-]+', args.rust_toolchain), f'{where}: invalid run options')
    return args


def _lean_version(root, toolchain, compiler=None):
    _keys(toolchain, {'lean'}, 'Lean toolchain')
    version = toolchain['lean']
    ref.require(isinstance(version, str) and
                re.fullmatch(r'Lean \(version [^,\s]+, [^,\s]+, commit [0-9a-f]{40}, [^,\s)]+\)', version),
                'Lean toolchain: invalid version record')
    pin = checked_lean_toolchain(root, version)
    ref.require((root / 'lean/lean-toolchain').read_text().strip() == pin['toolchain'],
                'Lean toolchain: inconsistent source selections')
    if compiler is not None:
        ref.require(isinstance(compiler, dict) and compiler.get('version') == version,
                    'Lean toolchain: differs from audit compiler version')
    return version


def _rust_versions(toolchain, selector):
    _keys(toolchain, {'cargo', 'rustc'}, 'SDK toolchain')
    ref.require(all(map(_text, toolchain.values())), 'SDK toolchain: missing Cargo or rustc version')
    lines = toolchain['rustc'].splitlines()
    pairs = [line.split(': ', 1) for line in lines[1:]]
    ref.require(all(len(pair) == 2 for pair in pairs), 'SDK toolchain: malformed rustc -vV')
    fields = dict(pairs)
    release = r'(\d+\.\d+\.\d+(?:[-+][\w.+-]+)?)'
    cargo = re.fullmatch(rf'cargo {release}(?: \([^\r\n]+\))?', toolchain['cargo'])
    rustc = re.fullmatch(rf'rustc {release}(?: \(([0-9a-f]{{7,40}}) (\d{{4}}-\d{{2}}-\d{{2}})\))?', lines[0])
    host, commit = fields.get('host', ''), fields.get('commit-hash', '')
    ref.require(cargo and rustc and len(fields) == len(pairs) and fields.get('binary') == 'rustc' and
                fields.get('release') == rustc[1] and re.fullmatch(r'[a-zA-Z0-9_]+(?:-[a-zA-Z0-9_.]+)+', host) and
                re.fullmatch(r'(?:[0-9a-f]{40}|unknown)', commit) and
                (rustc[2] is None or (commit.startswith(rustc[2]) and fields.get('commit-date') == rustc[3])),
                'SDK toolchain: inconsistent Cargo or rustc -vV')
    numeric = re.fullmatch(r'(\d+(?:\.\d+){0,2})(?:-(.+))?', selector)
    if numeric:
        pinned = numeric[1].split('.')
        ref.require(all(reported[1].split('.')[:len(pinned)] == pinned for reported in (cargo, rustc)),
                    'SDK toolchain: Cargo or rustc release differs from selected rustup toolchain')
        if numeric[2] and numeric[2].count('-') >= 2:
            ref.require(host == numeric[2], 'SDK toolchain: rustc host differs from rustup selection')


def _successful(record, files, label, stdout, stderr):
    ref.require(type(record['exitCode']) is int and record['exitCode'] == 0 and
                _same_identity(record['stdout'], files[stdout]) and _same_identity(record['stderr'], files[stderr]),
                f'{label}: raw execution receipt mismatch')


def _run_record(evidence, lane, files):
    record = check.decode((evidence / f'{lane}.run.json').read_bytes())
    _keys(record, {'command', 'cwd', 'exitCode', 'stdin', 'stdout', 'stderr', 'executable', 'toolchain'},
          lane + ' run')
    _successful(record, files, lane, f'{lane}.stdout.jsonl', f'{lane}.stderr')
    stdin = 'sdk-public.requests.jsonl' if lane == 'sdk-public' else 'requests.jsonl'
    ref.require(_same_identity(record['stdin'], files[stdin]), f'{lane}: run stdin identity mismatch')
    binary = record['executable']
    _keys(binary, {'bytes', 'sha256', 'path', 'format'}, lane + ' executable')
    _absolute(binary['path'], lane + ' executable')
    ref.require(record['command'] == [binary['path']] and _text(binary['format']) and
                type(binary['bytes']) is int and binary['bytes'] > 0 and
                isinstance(binary['sha256'], str) and re.fullmatch(r'[0-9a-f]{64}', binary['sha256']),
                f'{lane}: incomplete execution identity')
    return record


def _sdk_build(evidence, lane, files, lock, cwd, run, selector):
    build = check.decode((evidence / f'{lane}.build.json').read_bytes())
    _keys(build, {'command', 'cwd', 'exitCode', 'stdout', 'stderr', 'toolchain', 'cargoHome', 'lock',
                  'crateInputs', 'overlay', 'executable'}, lane + ' build')
    _successful(build, files, lane + ' build', f'{lane}.build.stdout', f'{lane}.build.stderr')
    ref.require(build['cwd'] == run['cwd'] == str(cwd), f'{lane}: observer caller cwd differs')
    ref.require(build['toolchain'] == run['toolchain'], f'{lane}: build/run toolchain differs')
    ref.require(_same_identity(build['executable'], run['executable']), f'{lane}: build/run executable differs')
    ref.require(_same_identity(build['lock'], lock), f'{lane}: wrong observer lock')
    ref.require(_same_inventory(build['crateInputs'], {n: files[f'sdk/{sdk.package_file(n)}'] for n in sdk.PACKAGES}),
                f'{lane}: wrong observer crate inputs')
    overlay = files['sdk-overlay.diff']
    ref.require(_same_identity(build['overlay'], overlay) if lane == 'sdk-tap' else build['overlay'] is None,
                f'{lane}: wrong observer overlay')
    argv = build['command']
    ref.require(_argv(argv) and '--target-dir' in argv[:-1], f'{lane}: missing observer target directory')
    target = _absolute(argv[argv.index('--target-dir') + 1], lane + ' target directory')
    ref.require(argv == _observer_command(lane, cwd, target.parent, selector),
                f'{lane}: wrong observer command (manifest, toolchain, target, features or SDK routing)')
    ref.require(run['executable']['path'] == str(target.parent / OBSERVER_BINARY),
                f'{lane}: wrong observer binary for target directory')
    return _absolute(build['cargoHome'], lane + ' cargo home')


def _native_provenance(root, evidence, manifest, files, *, compiler):
    lean = _run_record(evidence, 'lean', files)
    cwd = _absolute(lean['cwd'], 'Lean worker cwd')
    args = _launcher(manifest['launcher'], cwd)
    version = _lean_version(root, lean['toolchain'], compiler)
    worker = lean['executable']
    if args.lean is None:
        ref.require(worker['path'] == str(cwd / LEAN_EXE), 'Lean worker: wrong selected caller executable')
    rust, cargo_home = None, None
    for lane in LANES[1:]:
        sdk_run = _run_record(evidence, lane, files)
        home = _sdk_build(evidence, lane, files, manifest['source'][OBSERVER_LOCK], cwd,
                          sdk_run, args.rust_toolchain)
        if rust is None:
            rust, cargo_home = sdk_run['toolchain'], home
            _rust_versions(rust, args.rust_toolchain)
        else:
            ref.require(rust == sdk_run['toolchain'] and cargo_home == home,
                        'SDK lanes: different compiler or Cargo cache accounts')
    return {
        'lean': {'version': version, 'executable': worker, 'requestedWorker': args.lean,
                 'workerSelection': 'selected' if args.lean is None else 'explicit-override'},
        'rust': {'selector': args.rust_toolchain, **rust,
                 'toolchainSelection': 'selected' if args.rust_toolchain == OBSERVER_RUST else 'explicit-override'},
        'scope': {
            'leanCompiler': ('selected release and source commit; version matches audit account' if compiler is not None
                             else 'selected release and source commit; no audit account compared') +
                            '; native compiler binary identity not recorded',
            'leanWorker': ('selected worker path' if args.lean is None else
                           'explicit alternate worker; override path resolution and selected build not verified'),
            'sdkCompiler': ('selected observer Rust release' if args.rust_toolchain == OBSERVER_RUST else
                            'explicit Rust toolchain override; alias resolution not independently verified') +
                           '; retained compiler versions, not compiler binary identities',
            'execution': 'retained caller, build and run accounts; compiler host, executable target and execution '
                         'host are distinct; omitted binary correspondence and execution are not attested',
        },
    }


def read(args, root, *, compiler=None):
    """Recompare retained observations and return their checked provenance scope."""
    evidence = args.evidence.resolve()
    header = (evidence / 'evidence.json').read_bytes()
    pin = hashlib.sha256(header).hexdigest()
    if args.manifest_sha256 is not None:
        ref.require(pin == args.manifest_sha256, 'wrong independently selected evidence manifest')
    manifest = check.decode(header)
    _keys(manifest, {'schema', 'source', 'files', 'host', 'launcher', 'executables'}, 'native manifest')
    ref.require(manifest['schema'] == SCHEMA and manifest['executables'] == EXCLUDED and
                _same_inventory(manifest['source'], inventory(root)), 'evidence selection/source/contract mismatch')
    _keys(manifest['host'], {'platform', 'machine'}, 'native host')
    ref.require(all(map(_text, manifest['host'].values())), 'native host: incomplete execution host')
    present = {p.relative_to(evidence).as_posix() for p in evidence.rglob('*') if p.is_file() or p.is_symlink()}
    ref.require(present == {*EVIDENCE_FILES, 'evidence.json'}, 'evidence inventory mismatch')
    for name in present:
        path = evidence / name
        ref.require(path.resolve() == path, f'indirect evidence item: {name}')
    files = {name: identity(evidence / name) for name in EVIDENCE_FILES}
    ref.require(_same_inventory(manifest['files'], files), 'retained evidence identity mismatch')
    native = _native_provenance(root, evidence, manifest, files, compiler=compiler)
    archives = evidence / 'sdk'
    ref.require(sdk.overlay(archives) == (evidence / 'sdk-overlay.diff').read_bytes(), 'wrong SDK tap overlay')
    result = comparison(evidence, *suite(archives))
    ref.require(result == check.decode((evidence / 'comparison.json').read_bytes()), 'retained result mismatch')
    return {**native, 'manifestSha256': pin, 'launcher': manifest['launcher'], 'host': manifest['host'],
            'observations': result['observations'],
            'sdkArchives': {sdk.package_file(n): {**files[f'sdk/{sdk.package_file(n)}'], 'revision': p[2]}
                            for n, p in sdk.PACKAGES.items()}}


def execute(args: argparse.Namespace, root: Path):
    if args.grouphash_command == 'run':
        run(args, root.resolve())
    elif args.grouphash_command == 'read':
        result = read(args, root.resolve())
        print('matched retained GroupHash bytes, identities and controls; excluded executables not re-run')
        print(check.wire(result['scope']).decode().strip())
    else:
        raise ValueError(f'unknown GroupHash command {args.grouphash_command}')
    return 0