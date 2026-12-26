"""Qualify byte-level Pallas GroupHash through the Lean worker and locked SDKs."""

import argparse
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess as sp
import sys
import tempfile

from . import cases as plan, compare as check, controls, reference as ref, sdk

if __package__ == 'tools.grouphash':
    from ..lean_artifacts import PACKAGE_MODULES
    from ..lean_header import ModuleSources, imports_from, read_header
else:
    from lean_artifacts import PACKAGE_MODULES
    from lean_header import ModuleSources, imports_from, read_header

PROTOCOL_LOCK = 'atlas/source/source.lock.json'
PROTOCOL_COMMIT = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
PROTOCOL_SHA = 'a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8'
CONTRACT = 'requirements/current-contract.json'
OBSERVER_LOCK = 'tools/grouphash/native/Cargo.lock'
LEAN_EXE = 'lean/.lake/build/bin/grouphash_vectors'
LEAN_WORKER = 'Zcash.Runtime.Pallas.GroupHash'
SCHEMA = 'zpoon.grouphash.qualification.v1'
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


def build_observer(lane, paths, args, root, evidence, work, rust):
    argv = ['cargo', '+' + args.rust_toolchain, 'build', '--offline', '--locked', '-j2',
            '--manifest-path', root / 'tools/grouphash/native/Cargo.toml', '--target-dir', work / 'target',
            '--config', 'paths=' + check.wire(list(map(str, paths))).decode().strip()]
    if lane == 'sdk-tap':
        argv.extend(('--features', 'sdk-tap'))
    env = dict(os.environ, CARGO_HOME=str(sdk.cargo_home(args.cargo_home)))
    receipt = command(argv, root, evidence / f'{lane}.build.stdout', evidence / f'{lane}.build.stderr',
                      timeout=args.timeout, env=env)
    receipt.update(toolchain=rust, cargoHome=env['CARGO_HOME'], lock=identity(root / OBSERVER_LOCK),
                   crateInputs={name: identity(evidence / 'sdk' / sdk.package_file(name)) for name in sdk.PACKAGES},
                   overlay=identity(evidence / 'sdk-overlay.diff') if lane == 'sdk-tap' else None)
    binary = work / 'target/debug/grouphash-observer'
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
        paths = []
        for package in sdk.PACKAGES:
            with sdk.Archive(sdk_archives, package) as archive:
                archive.tar.extractall(original, filter='data')
                paths.append(original / archive.stem)
        toolkit = '+' + args.rust_toolchain
        rust = {'cargo': host_command(['cargo', toolkit, '--version'], root),
                'rustc': host_command(['rustc', toolkit, '-vV'], root)}
        lean_toolchain = {'lean': host_command(['lean', '--version'], root / 'lean')}
        public_binary = build_observer('sdk-public', paths, args, root, evidence, work, rust)
        run_worker('sdk-public', public_binary, root, evidence, public_requests, args.timeout, rust)
        paths[0] = work / 'tap' / sdk.package_stem('pasta_curves')
        tap_binary = build_observer('sdk-tap', paths, args, root, evidence, work, rust)
        run_worker('sdk-tap', tap_binary, root, evidence, requests, args.timeout, rust)
        run_worker('lean', lean, root, evidence, requests, args.timeout, lean_toolchain)
    result = comparison(evidence, vectors, ledger, cases, public)
    (evidence / 'comparison.json').write_bytes(check.wire(result))
    ref.require(sources == inventory(root), 'qualification sources changed during run')
    actual_inventory = {name: identity(evidence / name) for name in EVIDENCE_FILES}
    manifest = {'schema': SCHEMA, 'source': sources, 'files': actual_inventory,
                'host': {'platform': platform.system(), 'machine': platform.machine()},
                'launcher': [sys.executable, *sys.argv],
                'executables': 'excluded; recorded by exact hash, size, file format and toolchain'}
    (evidence / 'evidence.json').write_bytes(check.wire(manifest))
    print(f"matched: {evidence / 'evidence.json'}")


def validate_record(evidence, lane, files):
    run = check.decode((evidence / f'{lane}.run.json').read_bytes())
    stdin = 'sdk-public.requests.jsonl' if lane == 'sdk-public' else 'requests.jsonl'
    ref.require(type(run['exitCode']) is int and run['exitCode'] == 0 and run['stdin'] == files[stdin] and
                run['stdout'] == files[f'{lane}.stdout.jsonl'] and run['stderr'] == files[f'{lane}.stderr'],
                f'{lane}: raw execution receipt mismatch')
    binary = run['executable']
    ref.require(run['command'] == [binary['path']] and all(binary[k] for k in ('path', 'format')) and
                type(binary['bytes']) is int and binary['bytes'] > 0 and
                re.fullmatch(r'[0-9a-f]{64}', binary['sha256']) and run['toolchain'],
                f'{lane}: incomplete execution identity')
    if lane == 'lean':
        return
    build = check.decode((evidence / f'{lane}.build.json').read_bytes())
    argv = build['command']
    config = argv[argv.index('--config') + 1]
    ref.require(config.startswith('paths='), f'{lane}: missing SDK source routing')
    paths = check.decode(config.removeprefix('paths=').encode())
    ref.require(type(build['exitCode']) is int and build['exitCode'] == 0 and build['executable'] == binary and
                build['toolchain'] == run['toolchain'] and
                build['stdout'] == files[f'{lane}.build.stdout'] and build['stderr'] == files[f'{lane}.build.stderr'] and
                build['crateInputs'] == {n: files[f'sdk/{sdk.package_file(n)}'] for n in sdk.PACKAGES} and
                argv[:1] == ['cargo'] and '--locked' in argv and '--offline' in argv and
                [Path(path).name for path in paths] == [sdk.package_stem(name) for name in sdk.PACKAGES] and
                [Path(path).parent.name for path in paths] ==
                ['tap' if lane == 'sdk-tap' else 'original', 'original', 'original'] and
                (lane == 'sdk-tap') == ('sdk-tap' in argv) and
                build['overlay'] == (files['sdk-overlay.diff'] if lane == 'sdk-tap' else None),
                f'{lane}: native build receipt mismatch')
    return build['lock']


def read(args, root):
    evidence = args.evidence.resolve()
    header = evidence / 'evidence.json'
    if args.manifest_sha256 is not None:
        ref.require(sdk.digest(header) == args.manifest_sha256, 'wrong independently selected evidence manifest')
    manifest = check.decode(header.read_bytes())
    ref.require(manifest['schema'] == SCHEMA and manifest['source'] == inventory(root),
                'evidence selection/source/contract mismatch')
    present = {p.relative_to(evidence).as_posix() for p in evidence.rglob('*') if p.is_file() or p.is_symlink()}
    ref.require(present == {*EVIDENCE_FILES, 'evidence.json'}, 'evidence inventory mismatch')
    for name in present:
        path = evidence / name
        ref.require(path.resolve() == path, f'indirect evidence item: {name}')
    files = {name: identity(evidence / name) for name in EVIDENCE_FILES}
    ref.require(files == manifest['files'], 'retained evidence identity mismatch')
    for lane in LANES:
        lock = validate_record(evidence, lane, files)
        if lane != 'lean':
            ref.require(lock == manifest['source'][OBSERVER_LOCK], f'{lane}: build used wrong observer lock')
    archives = evidence / 'sdk'
    ref.require(sdk.overlay(archives) == (evidence / 'sdk-overlay.diff').read_bytes(), 'wrong SDK tap overlay')
    result = comparison(evidence, *suite(archives))
    ref.require(result == check.decode((evidence / 'comparison.json').read_bytes()), 'retained result mismatch')
    print('matched retained GroupHash bytes, identities and controls; excluded executables not re-run')


def register(subparsers):
    parser = subparsers.add_parser('grouphash', help=__doc__)
    commands = parser.add_subparsers(dest='grouphash_command', required=True)
    live = commands.add_parser('run', help='run the full Lean and locked SDK roster into a fresh directory')
    live.add_argument('--out', required=True, type=Path)
    live.add_argument('--lean', type=Path, help=f'prepared Lean worker (default {LEAN_EXE})')
    live.add_argument('--cargo-home', type=Path, help='existing locked crate archive cache (default CARGO_HOME)')
    live.add_argument('--rust-toolchain', default='1.100.0', help='installed rustup toolchain')
    live.add_argument('--timeout', type=int, default=240, help='seconds per subprocess')
    retained = commands.add_parser('read', help='recompare the exact retained observation slice')
    retained.add_argument('--evidence', required=True, type=Path)
    retained.add_argument('--manifest-sha256', help='independently selected evidence.json SHA-256')


def execute(args: argparse.Namespace, root: Path):
    if args.grouphash_command == 'run':
        run(args, root.resolve())
    elif args.grouphash_command == 'read':
        read(args, root.resolve())
    else:
        raise ValueError(f'unknown GroupHash command {args.grouphash_command}')
    return 0