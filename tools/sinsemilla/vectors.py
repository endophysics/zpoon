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
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tomllib

import vectors_reference as ref

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ENGINES = ('native', 'lean')
FROZEN = HERE / 'vectors_frozen.json'
DRIVER = ROOT / 'lean/Tests/SinsemillaVectors.lean'
MANIFEST = HERE / 'native/Cargo.toml'
NATIVE_LOCK = MANIFEST.with_name('Cargo.lock')
OFFLINE_LOCK = ROOT / 'crates/offline-native/Cargo.lock'
SOURCE_FILES = (
    FROZEN, Path(__file__), HERE / 'vectors_reference.py', DRIVER, MANIFEST, NATIVE_LOCK,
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


def producer_receipts(evidence):
    locked_projection()
    commands = read_json(evidence / 'commands.json')
    ref.require([row['label'] for row in commands] == list(COMMAND_INPUTS), 'recorded command inventory')
    for row in commands:
        label = row['label']
        ref.require(type(row['exit']) is int and row['exit'] == 0 and
                    row['stdin'] == COMMAND_INPUTS[label] and row['argv'],
                    f'recorded command receipt: {label}')
        for stream in ('stdout', 'stderr'):
            ref.require((evidence / f'{label}.{stream}').is_file(), f'missing recorded {label} {stream}')
    build = commands[list(COMMAND_INPUTS).index('native-build')]['argv']
    ref.require({'--locked', '--offline'} <= set(build), 'native command is not locked/offline')
    identity = read_json(evidence / 'identity.json')
    ref.require(identity['source_sha256'] == digests(SOURCE_FILES, ROOT), 'captured source identity differs')
    ref.require(identity['locked_sources'] == ref.SOURCES, 'SDK source map differs')
    ref.require(set(identity['lean_companions']) == {str(p.relative_to(ROOT)) for p in lean_companions()} and
                all(isinstance(d, str) and len(d) == 64 and bytes.fromhex(d).hex() == d
                    for d in identity['lean_companions'].values()), 'captured Lean companion inventory differs')
    ref.require((evidence / 'SinsemillaReversedDriver.lean').read_text() == reversed_driver(),
                'changed source-order control driver')
    invocations = {c['label']: c['argv'] for c in commands}
    for key in ('native', 'coupled-native'):
        ref.require(invocations[key] == [identity['native_binary']['path']], f'wrong binary: {key}')
    ref.require(invocations['lean'][-2:] == ['--run', 'Tests/SinsemillaVectors.lean'] and
                invocations['coupled-lean'][:-1] == invocations['lean'][:-1] and
                Path(invocations['coupled-lean'][-1]).name == 'SinsemillaReversedDriver.lean',
                'wrong Lean driver')
    for executable in ('native_binary', 'lean_interpreter'):
        sha = identity[executable]['sha256']
        ref.require(len(sha) == 64 and bytes.fromhex(sha).hex() == sha, f'invalid {executable} digest')


def verify(evidence):
    ref.require(read_json(evidence / 'inventory.json') == inventory(evidence), 'retained evidence inventory differs')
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
        'native_binary': {'path': str(target), 'sha256': digest(target.read_bytes()), 'retained_under': str(build)},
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
