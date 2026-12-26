#!/usr/bin/env python3
"""Capture or verify request-indexed Sinsemilla observations (not a security claim).

Capture uses already installed Lean dependencies and the cached Cargo registry;
verify never executes either producer. Integrity checks pin the finite reference
inputs and compare semantic results, not diagnostic text. A detached replay is
not an attestation of the machine that performed the capture.
"""

import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys
import tomllib

import vectors_reference as ref

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
from lean_artifacts import checked_lean_toolchain

ENGINES = ('native', 'lean')
FROZEN = HERE / 'vectors_frozen.json'
DRIVER = ROOT / 'lean/Tests/SinsemillaVectors.lean'
MANIFEST = HERE / 'native/Cargo.toml'
NATIVE_LOCK = MANIFEST.with_name('Cargo.lock')
OFFLINE_LOCK = ROOT / 'crates/offline-native/Cargo.lock'
SOURCE_FILES = (
    FROZEN, Path(__file__), HERE / 'vectors_reference.py', HERE.parent / 'lean_artifacts.py', DRIVER, MANIFEST, NATIVE_LOCK,
    HERE / 'native/src/main.rs', OFFLINE_LOCK, ROOT / 'lean/lake-manifest.json',
    ROOT / 'lean/lean-toolchain', ROOT / 'rust-toolchain.toml', ROOT / 'toolchains.lock.toml',
    ROOT / 'lean/Zcash/Primitives/Pallas/Concrete.lean', ROOT / 'lean/Zcash/Primitives/Pallas/Generators.lean',
    ROOT / 'lean/Zcash/Primitives/Sinsemilla/Kernel.lean', ROOT / 'lean/Zcash/Primitives/Sinsemilla/Concrete.lean',
    ROOT / 'lean/Zcash/Pools/Orchard/Statement/Spec.lean', ROOT / 'lean/Zcash/Primitives/Pallas/Decode.lean',
    ROOT / 'lean/Zcash/Pools/Orchard/NoteTree/Spec.lean', ROOT / 'lean/Zcash/Pools/Orchard/NoteTree/Compression.lean',
)
COMMAND_INPUTS = {
    'cargo-version': None, 'rust-version': None, 'lean-version': None, 'lean-prefix': None,
    'native-build': None, 'native-features': None, 'native-architecture': None,
    'native': 'requests.json', 'lean': 'requests.json',
    'coupled-native': 'coupled-native-input.json', 'coupled-lean': 'coupled-lean-input.json',
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def parse(data):
    def strict(pairs):
        value = {}
        for k, v in pairs:
            if k in value:
                raise ValueError(f'duplicate JSON key {k}')
            value[k] = v
        return value

    def invalid(constant):
        raise ValueError(f'invalid JSON number {constant}')

    return json.loads(data, object_pairs_hook=strict, parse_constant=invalid)


def read_json(path):
    return parse(path.read_bytes())


def put(path, value):
    with path.open('xb') as f:
        f.write(canonical(value))


class Mismatch(ValueError):
    def __init__(self, kind, key):
        self.kind, self.key = kind, key
        super().__init__(f'{kind}: {key}')


def index(rows):
    if not isinstance(rows, list):
        raise Mismatch('not a row array', '')
    seen = {}
    for row in rows:
        if not isinstance(row, dict) or set(row) != {'id', 'result'} or not isinstance(row['id'], str):
            raise Mismatch('invalid row', '')
        key = row['id']
        if key in seen:
            raise Mismatch('duplicate row', key)
        seen[key] = row['result']
    return seen


def compare(actual, expected):
    got, want = index(actual), index(expected)
    if missing := sorted(want.keys() - got.keys()):
        raise Mismatch('missing row', missing[0])
    if extra := sorted(got.keys() - want.keys()):
        raise Mismatch('unexpected row', extra[0])
    for key, result in want.items():
        # JSON normalization, rather than Python's bool == int coercion.
        if canonical(got[key]) != canonical(result):
            raise Mismatch('wrong result', key)


def baseline(evidence):
    frozen = read_json(FROZEN)
    ref.require(frozen['schema'] == 1, 'frozen data version')
    lit = ref.literals(evidence / 'literals', frozen)
    req = ref.requests(lit, frozen)
    expected = {e: ref.expected(lit, req, e) for e in ENGINES}
    for name, value in {'requests': req, **expected}.items():
        ref.require(digest(canonical(value)) == frozen['sha256'][name], f'frozen {name} disagree')
    anchors = {'orchard_empty_root': lit.empty[-1], 'orchard_ivk_x': lit.keys['ivk'],
               'orchard_note_cmx': lit.keys['note_cmx']}
    ref.require(anchors == frozen['anchors'], 'published anchors disagree')
    return lit, req, expected


def locked_projection():
    def packages(path):
        return tomllib.loads(path.read_text())['package']

    def provenance(p):
        return p['name'], p['version'], p.get('source'), p.get('checksum')

    parent = {provenance(p) for p in packages(OFFLINE_LOCK)}
    client = {provenance(p) for p in packages(NATIVE_LOCK) if p['name'] != 'sinsemilla-vectors'}
    ref.require(client <= parent and all(source and sha for _, _, source, sha in client),
                f'native resolution is not an exact offline-native lock projection: {client - parent}')


def pick(rows, key):
    return next(row for row in rows if row['id'] == key)


def coupled_requests(req):
    original = [pick(req, key) for key in ('bits-9', 'zero-11')]
    return original, [{**row, 'bits': row['bits'][::-1]} for row in original]


def reversed_driver():
    body = DRIVER.read_text()
    old = 'hashOut (← j.getObjValAs? String "domain") (BitVec.ofBoolListLE (← bitsIn j))'
    new = 'hashOut (← j.getObjValAs? String "domain") (BitVec.ofBoolListLE (← bitsIn j).reverse)'
    ref.require(body.count(old) == 1, 'coupled raw reader injection site')
    return body.replace(old, new)


def reject(rows, want, kind, key):
    try:
        compare(rows, want)
    except Mismatch as exc:
        ref.require((exc.kind, exc.key) == (kind, key), f'wrong control rejection: {exc}')
        return {'rejected': exc.kind, 'id': exc.key}
    raise ValueError(f'negative control accepted: {kind}: {key}')


def controls(evidence, lit, req, expected, actual):
    want, positive = expected['lean'], actual['lean']
    reports = {}
    # Replacements are evaluated arithmetic or semantic evidence perturbations,
    # not source-text/compiler failures. Other observed rows remain untouched.
    faults = {
        'complete': 'toy-equal', 'identity-left': 'toy-left-identity',
        'identity-right': 'toy-right-identity', 'incomplete-blinding': 'toy-blind-defined-identity',
        'new-accumulator': 'toy-old-accumulator', 'byte-padding': 'bits-9', 'one-padding': 'bits-9',
        'bit-order': 'bits-9', 'limit-plus-one': 'one-over', 'wrong-M': 'commit-note-nonzero',
        'wrong-r': 'commit-note-nonzero', 'off-by-one-generator': 'index-1023',
        'layer-reversal': 'tree-level-00', 'tree-order': 'tree-level-00',
        'note-field-order': 'orchard-note-vector', 'ivk-field-order': 'orchard-key-vector',
    }
    for fault, key in faults.items():
        rows = deepcopy(positive)
        changed = ref.observe(lit, pick(req, key), 'lean', fault)
        pick(rows, key)['result'] = changed
        reports[fault] = {'observed': changed, **reject(rows, want, 'wrong result', key)}

    def perturb(fault, key, change, kind='wrong result'):
        rows = deepcopy(positive)
        changed = change(rows, pick(rows, key))
        reports[fault] = {'observed': changed, **reject(rows, want, kind, key)}

    def replace(key):
        def change(rows, row):
            row['result'] = pick(rows, key)['result']
            return row['result']
        return change

    perturb('omitted-unchanged-result', 'zero-padded-1', lambda rows, row: rows.remove(row), 'missing row')
    perturb('duplicate-result', 'bit-1', lambda rows, row: rows.append(row), 'duplicate row')
    perturb('fake-result-after-real-call', 'tree-level-00', replace('tree-level-31'))
    perturb('operational-as-undefined', 'one-over', replace('toy-undefined-left'))

    def missing_generator(_, row):
        row['result']['s'].pop(1023)
        return {'s_count': len(row['result']['s'])}

    perturb('omitted-generator-result', 'full-s-q-r', missing_generator)

    # The actual modified Lean reader on original bytes agrees with actual Rust
    # on reversed source bits. Their common-mode result is still wrong.
    original, changed = coupled_requests(req)
    ref.require(read_json(evidence / 'coupled-lean-input.json') == original, 'coupled original fixture')
    ref.require(read_json(evidence / 'coupled-native-input.json') == changed, 'coupled changed fixture')
    ids = {row['id'] for row in changed}
    for engine in ENGINES:
        seen = read_json(evidence / f'coupled-{engine}.stdout')
        compare(seen, ref.expected(lit, changed, engine))
        initial = [row for row in expected[engine] if row['id'] in ids]
        reports[f'coupled-source-{engine}'] = reject(seen, initial, 'wrong result', 'bits-9')
    compare(read_json(evidence / 'coupled-native.stdout'), read_json(evidence / 'coupled-lean.stdout'))
    return reports


def inventory(evidence):
    return {p.relative_to(evidence).as_posix(): digest(p.read_bytes())
            for p in sorted(evidence.rglob('*')) if p.is_file() and p.name != 'inventory.json'}


def digests(paths, root):
    return {str(p.relative_to(root)): digest(p.read_bytes()) for p in paths}


def lean_companions():
    lean_root = ROOT / 'lean'
    for source in SOURCE_FILES:
        if source.is_relative_to(lean_root / 'Zcash'):
            compiled = lean_root / '.lake/build/lib/lean' / source.relative_to(lean_root)
            for ext in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig'):
                yield compiled.with_suffix(ext)


def recorded_path(value, cwd=None):
    """Compare paths on the producer, never resolve them on the reviewer's machine."""
    path = PurePosixPath(value)
    projected = path.parts and path.parts[0] in ('$SOURCE', '$OUTPUT', '$HOME', '$TEMP')
    ref.require('..' not in path.parts and (projected or path.is_absolute() or cwd is not None),
                f'invalid producer path: {value}')
    return path if projected or path.is_absolute() else cwd / path


def architecture(description):
    # `file` reports additional loader, ABI and debug details on some systems.
    match = re.match(r'(Mach-O|ELF) (32|64)-bit (?:[LM]SB )?(?:pie )?executable,? (?:ARM )?([\w-]+)', description)
    ref.require(match, 'unrecognized vector architecture')
    fmt, bits, cpu = match.groups()
    cpu = {'aarch64': 'arm64', 'x86-64': 'x86_64'}.get(cpu, cpu)
    return f'{fmt}/{bits}/{cpu}'


def observed_architecture(evidence, target):
    path, sep, description = (evidence / 'native-architecture.stdout').read_text().strip().partition(': ')
    ref.require(sep and '\n' not in description and recorded_path(path) == target, 'wrong architecture target')
    return architecture(description)


def cargo_options(args):
    # Parse the selected package/profile, not a bag of flags. Selection options
    # are singletons; an unrelated or repeated selector cannot shadow one.
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False, exit_on_error=False)
    for flag in ('--manifest-path', '--target-dir', '--target', '--bin', '--profile'):
        parser.add_argument(flag, action='append', default=[])
    parser.add_argument('-p', '--package', action='append', default=[])
    parser.add_argument('-r', '--release', action='store_true')
    for flag in ('--locked', '--offline', '--frozen', '--timings'):
        parser.add_argument(flag, action='store_true')
    parser.add_argument('-e', '--edges')
    parser.add_argument('-j', '--jobs')
    parser.add_argument('-q', '--quiet', action='store_true')
    parser.add_argument('-v', '--verbose', action='count')
    parser.add_argument('--color')
    parser.add_argument('--message-format')
    try:
        options, unknown = parser.parse_known_args(args)
    except argparse.ArgumentError as exc:
        raise ValueError(f'bad cargo arguments: {exc}') from exc
    ref.require(not unknown, f'unexpected cargo arguments: {unknown}')
    ref.require(options.frozen or (options.locked and options.offline), 'native command is not locked/offline')
    return options


def check_invocations(evidence, commands, identity):
    rows = {r['label']: r for r in commands}
    argv = {k: row['argv'] for k, row in rows.items()}
    source = recorded_path(rows['native-build']['cwd'])
    ref.require(source.is_absolute() or source == PurePosixPath('$SOURCE'), 'wrong projected source root')
    for label, row in rows.items():
        cwd = source / 'lean' if 'lean' in label else source
        ref.require(recorded_path(row['cwd']) == cwd, f'wrong working directory: {label}')

    project = tomllib.loads((ROOT / 'toolchains.lock.toml').read_text())['project']
    rust = project['rust']
    ref.require(tomllib.loads((ROOT / 'rust-toolchain.toml').read_text())['toolchain']['channel'] == rust,
                'inconsistent Rust selection')
    for label, tool in [('cargo-version', 'cargo'), ('rust-version', 'rustc')]:
        args = argv[label]
        ref.require(args[:2] == [tool, '+' + rust] and
                    (args[2:] in (['--version'], ['-V'], ['-vV']) or sorted(args[2:]) == ['--verbose', '--version']),
                    f'wrong {tool} version command')
        text = (evidence / f'{label}.stdout').read_text()
        ref.require(text.split()[:2] == [tool, rust], f'wrong {tool} version')
        if tool == 'rustc':
            short = re.match(r'rustc \S+ \(([0-9a-f]+)\b', text)
            ref.require(re.findall(r'^release: (\S+)$', text, re.M) == [rust] and
                        re.findall(r'^commit-hash: (\S+)$', text, re.M) == [project['rust_commit']] and
                        (not short or project['rust_commit'].startswith(short[1])), 'wrong rustc revision')

    binary = identity['native_binary']
    target = recorded_path(binary['path'])
    build = recorded_path(binary['retained_under'])
    name = tomllib.loads(MANIFEST.read_text())['package']['name']
    for label, action in [('native-build', 'build'), ('native-features', 'tree')]:
        args = argv[label]
        ref.require(args[:3] == ['cargo', '+' + rust, action], f'wrong cargo command: {label}')
        opts = cargo_options(args[3:])
        ref.require(len(opts.manifest_path) == 1 and
                    recorded_path(opts.manifest_path[0], source) == source / MANIFEST.relative_to(ROOT) and
                    opts.package in ([], [name]), f'wrong manifest or package: {label}')
        if action == 'build':
            ref.require(len(opts.target_dir) == 1 and recorded_path(opts.target_dir[0], source) == build and
                        opts.bin in ([], [name]) and len(opts.target) <= 1 and
                        all(re.fullmatch(r'[\w-]+', triple) for triple in opts.target) and
                        (opts.profile + (['release'] if opts.release else [])) == ['release'] and
                        target == build.joinpath(*opts.target, 'release', name), 'wrong native build target')
        else:
            ref.require(opts.edges == 'features', 'wrong cargo feature observation')
    for label in ('native', 'coupled-native'):
        ref.require(argv[label] == [binary['path']], f'wrong binary: {label}')
    ref.require(argv['native-architecture'] == ['file', binary['path']] and
                observed_architecture(evidence, target) == binary['architecture'], 'vector architecture differs')

    lean = checked_lean_toolchain(ROOT, (evidence / 'lean-version.stdout').read_text())
    prefix = recorded_path((evidence / 'lean-prefix.stdout').read_text().strip())
    interpreter = recorded_path(identity['lean_interpreter']['path'])
    ref.require((ROOT / 'lean/lean-toolchain').read_text().strip() == lean['toolchain'] and
                interpreter == prefix / 'bin/lean', 'wrong Lean interpreter prefix')
    for label in ('lean-version', 'lean-prefix', 'lean', 'coupled-lean'):
        args = argv[label]
        if args[0] == 'env':
            args = args[1:]
            while args and re.fullmatch(r'LEAN_(NUM_THREADS|STACK_SIZE_KB)=\d+', args[0]):
                args = args[1:]
        ref.require(len(args) >= 4 and args[:2] == ['lake', 'env'] and args[2] in ('lean', str(interpreter)),
                    f'wrong Lean interpreter: {label}')
        if label in ('lean-version', 'lean-prefix'):
            expected = '--version' if label == 'lean-version' else '--print-prefix'
            ref.require(args[3:] == [expected], f'wrong Lean observation: {label}')
        else:
            driver = (source / DRIVER.relative_to(ROOT) if label == 'lean' else
                      recorded_path(identity['output']) / 'SinsemillaReversedDriver.lean')
            ref.require(len(args) == 5 and args[3] == '--run' and recorded_path(args[4], source / 'lean') == driver,
                        f'wrong Lean driver: {label}')


def producer_receipts(evidence):
    ref.require(read_json(evidence / 'inventory.json') == inventory(evidence), 'retained evidence inventory differs')
    locked_projection()
    commands = read_json(evidence / 'commands.json')
    ref.require([row['label'] for row in commands] == list(COMMAND_INPUTS), 'recorded command inventory')
    for row in commands:
        label = row['label']
        ref.require(type(row['exit']) is int and row['exit'] == 0 and
                    row['stdin'] == COMMAND_INPUTS[label] and isinstance(row['argv'], list) and row['argv'] and
                    all(isinstance(arg, str) and arg for arg in row['argv']),
                    f'recorded command receipt: {label}')
        for stream in ('stdout', 'stderr'):
            ref.require((evidence / f'{label}.{stream}').is_file(), f'missing recorded {label} {stream}')
    identity = read_json(evidence / 'identity.json')
    check_invocations(evidence, commands, identity)
    ref.require(identity['source_sha256'] == digests(SOURCE_FILES, ROOT), 'captured source identity differs')
    ref.require(identity['locked_sources'] == ref.SOURCES, 'SDK source map differs')
    ref.require(set(identity['lean_companions']) == {str(p.relative_to(ROOT)) for p in lean_companions()} and
                all(isinstance(d, str) and len(d) == 64 and bytes.fromhex(d).hex() == d
                    for d in identity['lean_companions'].values()), 'captured Lean companion inventory differs')
    ref.require((evidence / 'SinsemillaReversedDriver.lean').read_text() == reversed_driver(),
                'changed source-order control driver')
    for executable in ('native_binary', 'lean_interpreter'):
        sha = identity[executable]['sha256']
        ref.require(len(sha) == 64 and bytes.fromhex(sha).hex() == sha, f'invalid {executable} digest')


def verify(evidence):
    producer_receipts(evidence)
    lit, req, expected = baseline(evidence)
    ref.require((evidence / 'requests.json').read_bytes() == canonical(req), 'request bytes differ')
    actual = {}
    for e in ENGINES:
        ref.require((evidence / f'expected-{e}.json').read_bytes() == canonical(expected[e]), f'{e} expected bytes differ')
        actual[e] = read_json(evidence / f'{e}.stdout')
        compare(actual[e], expected[e])
    reports = controls(evidence, lit, req, expected, actual)
    ref.require(read_json(evidence / 'controls.json') == reports, 'control reports differ')
    return {**{e: len(actual[e]) for e in ENGINES}, 'controls': len(reports)}


def capture(evidence, build, registry, toolchain):
    locked_projection()
    evidence.mkdir(parents=True, exist_ok=True)
    ref.require(not any(evidence.iterdir()), f'capture needs an empty evidence directory: {evidence}')
    build.mkdir(parents=True, exist_ok=True)
    target = build / 'release/sinsemilla-vectors'
    (evidence / 'literals').mkdir()
    for name, path in ref.SOURCES.items():
        shutil.copyfile(registry / path, evidence / 'literals' / name)
    for crate in ('sinsemilla-0.2.0', 'orchard-0.16.0'):
        shutil.copyfile(registry / crate / 'LICENSE-MIT', evidence / 'literals' / (crate + '-LICENSE-MIT'))
    lit, req, expected = baseline(evidence)
    original, changed = coupled_requests(req)
    put(evidence / 'requests.json', req)
    put(evidence / 'coupled-lean-input.json', original)
    put(evidence / 'coupled-native-input.json', changed)
    overlay = evidence / 'SinsemillaReversedDriver.lean'
    overlay.write_text(reversed_driver())
    for engine, rows in expected.items():
        put(evidence / f'expected-{engine}.json', rows)
    commands = []

    def run(label, command, cwd=ROOT, stdin=None, read_result=False):
        command = [str(arg) for arg in command]
        ref.require(label not in {record['label'] for record in commands}, f'duplicate command label: {label}')
        log = {'label': label, 'argv': command, 'cwd': str(cwd),
               'stdin': stdin.name if stdin else None}
        commands.append(log)
        try:
            data = stdin.read_bytes() if stdin else None
            with (evidence / f'{label}.stdout').open('xb') as out, (evidence / f'{label}.stderr').open('xb') as err:
                result = subprocess.run(command, cwd=cwd, input=data, stdout=out, stderr=err, timeout=180, check=False)
            log['exit'] = result.returncode
            ref.require(result.returncode == 0, f'{label} failed; see retained stderr/stdout')
        finally:
            (evidence / 'commands.json').write_bytes(canonical(commands))
        if read_result:
            return read_json(evidence / f'{label}.stdout')

    cargo = ['cargo', '+' + toolchain]
    lean = ['env', 'LEAN_NUM_THREADS=2', 'lake', 'env', 'lean']
    run('cargo-version', cargo + ['--version'])
    run('rust-version', ['rustc', '+' + toolchain, '-vV'])
    run('lean-version', lean + ['--version'], ROOT / 'lean')
    run('lean-prefix', lean + ['--print-prefix'], ROOT / 'lean')
    lean_binary = Path((evidence / 'lean-prefix.stdout').read_text().strip()) / 'bin/lean'
    run('native-build', cargo + ['build', '--locked', '--offline', '--release', '--jobs', '2',
                                '--manifest-path', MANIFEST, '--target-dir', build])
    run('native-features', cargo + ['tree', '--locked', '--offline', '-e', 'features', '--manifest-path', MANIFEST])
    run('native-architecture', ['file', target])
    put(evidence / 'identity.json', {
        'host': platform.platform(), 'machine': platform.machine(),
        'output': str(evidence),
        'native_binary': {'path': str(target), 'sha256': digest(target.read_bytes()), 'retained_under': str(build),
                          'bytes': target.stat().st_size, 'architecture': observed_architecture(evidence, target)},
        'lean_interpreter': {'path': str(lean_binary), 'sha256': digest(lean_binary.read_bytes())},
        'lean_companions': digests(lean_companions(), ROOT),
        'source_sha256': digests(SOURCE_FILES, ROOT),
        'locked_sources': ref.SOURCES,
        'limitations': [
            'Native observations call HashDomain, CommitDomain, Hashable and Orchard public note/key APIs.',
            'Native chunks are a diagnostic reconstruction; Q/R are observed at actual CommitDomain accessors.',
            'The test-only client enables Sinsemilla test-dependencies for Q/R; it adds no resolved dependencies.',
            'Toy operations and domain-admission errors are Lean-only; native oversize is a caught panic.',
            'No cryptographic security or universal implementation-equivalence claim.',
            'Detached verification does not authenticate the recorded executable or Lean companions.',
            'Dependency selections: offline-native lock projection and installed lean/lake-manifest.json.',
        ],
    })
    actual = {}
    for engine, cmd, cwd in (('native', [target], ROOT),
                             ('lean', lean + ['--run', DRIVER.relative_to(ROOT / 'lean')], ROOT / 'lean')):
        observed = run(engine, cmd, cwd, evidence / 'requests.json', read_result=True)
        compare(observed, expected[engine])
        actual[engine] = observed
    run('coupled-native', [target], ROOT, evidence / 'coupled-native-input.json')
    run('coupled-lean', lean + ['--run', overlay], ROOT / 'lean', evidence / 'coupled-lean-input.json')
    put(evidence / 'controls.json', controls(evidence, lit, req, expected, actual))
    put(evidence / 'inventory.json', inventory(evidence))
    return verify(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='command', required=True)
    produce = subs.add_parser('capture', help='run both scoped producers, retain raw observations')
    produce.add_argument('--output', type=Path, required=True)
    produce.add_argument('--build-dir', type=Path, required=True)
    produce.add_argument('--registry', type=Path, required=True, help='cached crates.io source registry directory')
    produce.add_argument('--rust-toolchain', default='1.91.0', help='installed rustup toolchain (default: project pin)')
    check = subs.add_parser('verify', help='verify retained results against the immutable vectors')
    check.add_argument('--evidence', type=Path, required=True)
    args = parser.parse_args()
    try:
        counts = (capture(args.output.resolve(), args.build_dir.resolve(), args.registry.resolve(), args.rust_toolchain)
                  if args.command == 'capture' else verify(args.evidence.resolve()))
    except (ValueError, StopIteration, KeyError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f'sinsemilla vectors: {exc}')
    print(canonical(counts).decode(), end='')


if __name__ == '__main__':
    main()
