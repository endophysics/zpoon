#!/usr/bin/env python3
"""RedJubjub qualification. Detached (Python 3.11+ standard library):

  python3 -B tools/redjubjub/arithmetic.py read evidence/arithmetic --challenge

Rebuild in a provisioned worktree, with the locked Lean dependencies, already
built redjubjub_history objects, pinned Rust toolchain and offline Cargo cache:

  LEAN_NUM_THREADS=3 CARGO_BUILD_JOBS=3 python3 -B tools/redjubjub/arithmetic.py \
    capture NEW_DIR --observed SELECTED_HISTORY/observed --fork V5_NATIVE_DIR

Package index.json, source/ and raw/ only. Never package build/ (local executables)
or diagnostics/. This reader checks observations, not the authenticity of the
outer capsule, validity of foreign proofs, or identity of an unprovided binary.
"""

import argparse
from collections import Counter
from dataclasses import asdict
import json
from pathlib import Path
import re
import tomllib

import arithmetic_build as build
from arithmetic_build import HERE, ROOT, CLIENT, ARITHMETIC, PROBE, RED, ROUTE, HEX, bytes_id, wire
import arithmetic_reference as reference
from arithmetic_reference import require
from lean_artifacts import PACKAGE_MODULES, PROJECT_MODULES
from offline_config import strict_json

RUNS = ('lean-version', 'client-lean', 'client-link', 'arithmetic-lean', 'arithmetic-link',
        'cargo', 'rustc', 'sdk-build', 'interpreted', 'client', 'arithmetic', 'sdk')
STREAMS = ('stdin', 'stdout', 'stderr')
RAW = {'host.json', 'lean-inputs.json', 'sdk-sources.json', 'reference.json',
       *(name + '.json' for name in RUNS), *(f'{name}.{s}.raw' for name in RUNS for s in STREAMS)}
TOOLS = ('sapling_reference', 'v5_cases', 'v6_reference', 'zip244_reference', 'zip229_reference',
         'sprout_cases', 'orchard_action_reference', 'offline_config', 'upgrade_identities',
         'lean_artifacts', 'lean_header')
SOURCES = (CLIENT, ARITHMETIC, PROBE / 'src/main.rs', PROBE / 'Cargo.toml', PROBE / 'Cargo.lock',
           *(HERE / name for name in ('arithmetic.py', 'arithmetic_reference.py', 'arithmetic_build.py')),
           *(HERE.parent / (name + '.py') for name in TOOLS))
CLIENT_OUTPUT = b'ok: full-group arithmetic, H429 V6 SpendAuth and derived Binding, changed role and message\n'
SDK_PROFILES = {
    'jubjub-0.11.1': ['alloc', 'bits', 'default', 'zeroize'],
    'redjubjub-0.9.0': ['default', 'serde', 'std', 'zeroize'],
    'reddsa-0.6.1': ['alloc', 'default', 'hex', 'serde', 'std', 'thiserror', 'zeroize'],
    'blake2b_simd-1.0.5': ['default', 'std'],
}


def expected(directory):
    bundles, rows = reference.vectors(directory)
    results = {'interpreted.stdout.raw': CLIENT_OUTPUT, 'client.stdout.raw': CLIENT_OUTPUT}
    for actor, field in [('arithmetic', 'lean'), ('sdk', 'sdk')]:
        selected = [(r, getattr(r, field)) for r in rows if getattr(r, field) is not None]
        results[actor + '.stdin.raw'] = ''.join(r.request() for r, _ in selected).encode()
        results[actor + '.stdout.raw'] = ''.join(f'{r.name}\t{answer}\n' for r, answer in selected).encode()
    summary = {'cases': len(rows), 'roles': Counter(r.fields[0] for r in rows),
               'sdkOperations': Counter(r.sdk.split('\t', 1)[0] for r in rows if r.sdk),
               'mutations': Counter(r.fields[1] for r in rows if r.fields[0] == 'mutate')}
    results['reference.json'] = wire({
        'scope': 'Only original/* are genuine source cases. Component/mutant cases do not assert valid transactions.',
        'issued': {'stream': 'issued-originals.jsonl', 'sha256': reference.ISSUED, 'lines': [412, 425, 429]},
        'fork': 'v5-native.{stdin,stdout}.raw first three frames: hello/project/execute',
        'originals': {name: asdict(bundle) for name, bundle in bundles.items()},
        'stages': {r.name: r.stage for r in rows if r.stage}, 'summary': summary})
    return results, summary


def read_files(path, names):
    require(not path.is_symlink() and {p.name for p in path.iterdir()} == set(names), 'wrong members: ' + path.name)
    files = {}
    for name in names:
        p = path / name
        require(not p.is_symlink() and p.is_file(), 'indirect member: ' + name)
        files[name] = p.read_bytes()
    return files


def make_index(raw):
    return wire({'schema': 'redjubjub-arithmetic/1', 'raw': {k: bytes_id(v) for k, v in raw.items()},
                 'originalInputs': reference.SOURCE_PINS, 'actorsAndReader': build.source_id(SOURCES)})


def valid_id(item):
    return (set(item) == {'bytes', 'sha256'} and type(item['bytes']) is int and item['bytes'] > 0 and
            re.fullmatch('[0-9a-f]{64}', item['sha256']) is not None)


def sdk_build(raw, logs, project, binaries):
    native = project / 'tools/redjubjub/native'
    executable = binaries / 'sdk/release/redjubjub-observe'
    require(logs['sdk-build']['command'] == [*build.CARGO, str(binaries / 'sdk')] and
            logs['sdk']['command'] == [str(executable)] and
            logs['sdk-build']['products'] == logs['sdk']['products'], 'SDK launch binding')
    for tool, commit in [('cargo', 'ea2d97820c16195b0ca3fadb4319fe512c199a43'),
                         ('rustc', 'f8297e351a40c1439a467bbbb6879088047f50b3')]:
        argv = logs[tool]['command']
        version = raw[tool + '.stdout.raw'].decode().splitlines()
        require(Path(argv[0]).name == tool and argv[1:] == ['-Vv'] and 'release: 1.91.0' in version and
                'commit-hash: ' + commit in version, tool + ' version')
    rows = [strict_json(line, 'Cargo event') for line in raw['sdk-build.stdout.raw'].splitlines()]
    require(rows[-1] == {'reason': 'build-finished', 'success': True}, 'Cargo build failed')
    artifacts = [x for x in rows if x['reason'] == 'compiler-artifact']
    binary, = [x for x in artifacts if x['executable'] is not None]
    require(binary['target']['src_path'] == str(native / 'src/main.rs') and
            binary['manifest_path'] == str(native / 'Cargo.toml') and binary['target']['kind'] == ['bin'] and
            binary['executable'] == str(executable) and binary['profile']['opt_level'] == '3' and
            binary['fresh'] is False, 'SDK binary artifact')
    lock = tomllib.loads((PROBE / 'Cargo.lock').read_text())
    pins = {p['name'] + '-' + p['version']: p['checksum'] for p in lock['package'] if 'checksum' in p}
    sdk = strict_json(raw['sdk-sources.json'], 'SDK dependencies')
    active = {name: pin for name, pin in pins.items()
              if name.rsplit('-', 1)[0] not in {'ff_derive', 'autocfg', 'num-bigint', 'num-integer', 'num-traits', 'addchain'}}
    require(set(sdk) == set(active), 'locked SDK package inventory')
    seen = {}
    for x in artifacts:
        if x is binary or x['target']['kind'] == ['custom-build']:
            continue
        package = Path(x['manifest_path']).parent.name
        require(package in sdk and package not in seen and x['package_id'] ==
                'registry+https://github.com/rust-lang/crates.io-index#' + package.rsplit('-', 1)[0] + '@' + package.rsplit('-', 1)[1],
                'Cargo package/manifest association')
        files = sdk[package]['files']
        require(sdk[package]['crate']['sha256'] == active[package] and 'Cargo.toml' in files and
                str(Path(x['target']['src_path']).relative_to(Path(x['manifest_path']).parent)) in files and
                all(valid_id(f) for f in files.values()), 'selected SDK source identities')
        seen[package] = x['features']
    require(set(seen) == set(active) and all(seen[k] == v for k, v in SDK_PROFILES.items()), 'selected SDK features')


def lean_build(raw, logs, project, binaries):
    data = strict_json(raw['lean-inputs.json'], 'Lean inputs')
    modules, links = data['modules'], data['links']
    require(set(links) == {RED, ROUTE, HEX} and set(modules) == set().union(*links.values()) and
            all(k in v and v == sorted(set(v)) for k, v in links.items()) and
            set(links[RED]).issubset(links[ROUTE]), 'Lean module selection')
    for name, row in modules.items():
        owner = name.partition('.')[0]
        prefix = '' if owner in PROJECT_MODULES else '.lake/packages/' + PACKAGE_MODULES[owner] + '/'
        require(row['object'] == prefix + '.lake/build/ir/' + name.replace('.', '/') + '.c.o.export' and
                set(row['files']) == {'.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig', '.c.o.export'} and
                all(valid_id(x) for x in row['files'].values()), 'Lean module group: ' + name)
    version = raw['lean-version.stdout.raw']
    require(logs['lean-version']['command'] == ['lake', 'env', 'lean', '--version'] and
            b'Lean (version 4.37.1,' in version and b'commit 6be762c4573d467cf3159beda61a8e74cc269a36' in version,
            'Lean compiler identity')
    for label, src, roots in [('client', CLIENT, (RED,)), ('arithmetic', ARITHMETIC, (ROUTE, HEX))]:
        names = sorted({n for top in roots for n in links[top]})
        rsp = ''.join('"' + modules[n]['object'] + '"\n' for n in names).encode()
        source = project / src.relative_to(ROOT)
        exe, c, response = (str(binaries / (label + s)) for s in ('', '.c', '.rsp'))
        compiler, linker, actor = logs[label + '-lean'], logs[label + '-link'], logs[label]
        lean = ['lake', 'env', 'lean', '-R', str(source.parent)]
        require(compiler['command'] == [*lean, '-c', c, str(source)] and compiler['products']['source'] == build.identity(src)
                and compiler['products']['C'] == linker['products']['C'] and linker['products']['objects'] == bytes_id(rsp)
                and linker['command'] == ['lake', 'env', 'leanc', '-O2', '-o', exe, c, '@' + response]
                and actor['command'] == [exe] and actor['products'][label] == linker['products'][label], label + ' build binding')
        if label == 'client':
            require(logs['interpreted']['command'] == [*lean, '--run', str(source)] and
                    logs['interpreted']['products']['source'] == compiler['products']['source'], 'interpreted source')


def validate(raw, index, results):
    require(index == make_index(raw), 'fixed index')
    for name, expected_bytes in results.items():
        require(raw[name] == expected_bytes, 'semantics: ' + name)
    host = strict_json(raw['host.json'], 'host')
    architecture = {'arm64': 'aarch64'}.get(host['architecture'], host['architecture'])
    require(host['env'] == build.THREADS and valid_id(host['pythonExecutable']) and valid_id(host['lakeLauncher']) and
            ('host: ' + architecture + '-').encode() in raw['rustc.stdout.raw'], 'actor host')
    logs = {name: strict_json(raw[name + '.json'], name) for name in RUNS}
    project = Path(logs['lean-version']['cwd']).parent
    binaries = Path(logs['client']['command'][0]).parent
    for label, log in logs.items():
        cwd = project / ('tools/redjubjub/native' if label in ('cargo', 'rustc', 'sdk-build') else 'lean')
        streams = {s: bytes_id(raw[f'{label}.{s}.raw']) for s in STREAMS}
        require(type(log['exit']) is int and log['exit'] == 0 and log['cwd'] == str(cwd) and
                log['streams'] == streams and log['products'] and all(valid_id(p) for p in log['products'].values()),
                'launch envelope: ' + label)
        require((label == 'sdk-build' or not raw[label + '.stderr.raw']) and
                (label in ('sdk', 'arithmetic') or not raw[label + '.stdin.raw']), 'unexpected stream: ' + label)
    sdk_build(raw, logs, project, binaries)
    lean_build(raw, logs, project, binaries)


def challenges(raw, index, results):
    """Change only in memory. Reseal stream, launch and inner file index together."""
    killed = []

    def reject(name, changed, cause, *, fixed=False):
        try:
            validate(changed, index if fixed else make_index(changed), results)
        except ValueError as exc:
            if str(exc) != cause:
                raise
            killed.append(name)
            return
        raise ValueError('reader accepted ' + name)

    reject('fixed-corruption', raw | {'sdk.stdout.raw': raw['sdk.stdout.raw'] + b'x'}, 'fixed index', fixed=True)
    for name, stream, label, old, new in (
            ('foreign-role', 'sdk.stdout.raw', 'original/v5/spend-0', b'::SpendAuth', b'::Binding'),
            ('wrong-result', 'sdk.stdout.raw', 'original/v6/binding', b'\tok\n', b'\tinvalid\n'),
            ('omitted-binding', 'sdk.stdout.raw', 'original/coinbase/binding', None, None),
            ('ignored-consumption', 'sdk.stdout.raw', 'spend/positive', b'00726177', b'01726177'),
            ('altered-message', 'sdk.stdin.raw', 'binding/positive', b'00726177', b'01726177'),
            ('subgroup-filter', 'arithmetic.stdout.raw', 'admission/rk/mixed', b'\tok\n', b'\tsmallOrder\n'),
            ('mutant-survived', 'arithmetic.stdout.raw', 'mutant/uncofactored/spend/cofactored', b'true\tfalse', b'true\ttrue'),
            ('missing-ordered-source', 'arithmetic.stdout.raw', 'component/v5/ordered/source', None, None)):
        line, = [ln for ln in raw[stream].splitlines(keepends=True) if ln.startswith(label.encode() + b'\t')]
        change = b'' if old is None else line.replace(old, new, 1)
        require(line != change, 'challenge missed ' + name)
        data = raw[stream].replace(line, change, 1)
        actor, channel, _ = stream.split('.')
        log = json.loads(raw[actor + '.json'])
        log['streams'][channel] = bytes_id(data)
        reject(name, raw | {stream: data, actor + '.json': wire(log)}, 'semantics: ' + stream)
    wrong = json.loads(raw['sdk.json'])
    wrong['products']['sdk'] = json.loads(raw['client.json'])['products']['client']
    reject('foreign-executable', raw | {'sdk.json': wire(wrong)}, 'SDK launch binding')
    wrong = json.loads(raw['arithmetic-link.json'])
    wrong['products']['objects'] = json.loads(raw['client-link.json'])['products']['objects']
    reject('incomplete-link', raw | {'arithmetic-link.json': wire(wrong)}, 'arithmetic build binding')
    return killed


def seal(out, results):
    (out / 'raw/reference.json').write_bytes(results['reference.json'])
    raw = read_files(out / 'raw', RAW)
    index = make_index(raw)
    validate(raw, index, results)
    (out / 'index.json').write_bytes(index)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ops = parser.add_subparsers(dest='operation', required=True)
    capture = ops.add_parser('capture')
    capture.add_argument('directory', type=Path)
    capture.add_argument('--observed', type=Path, required=True)
    capture.add_argument('--fork', type=Path, required=True)
    read = ops.add_parser('read')
    read.add_argument('directory', type=Path)
    read.add_argument('--challenge', action='store_true')
    args = parser.parse_args()
    out = args.directory.resolve()
    if args.operation == 'capture':
        out.mkdir(parents=True)
        reference.stage(out / 'source', args.observed, args.fork)
        results, summary = expected(out / 'source')
        inputs = build.build_client(out)
        build.build_lean(out, 'arithmetic', ARITHMETIC, (ROUTE, HEX), inputs)
        build.build_sdk(out)
        build.execute(out, {a: results[a + '.stdin.raw'] for a in ('arithmetic', 'sdk')})
        seal(out, results)
    else:
        read_files(out / 'source', reference.SOURCE_PINS)
        results, summary = expected(out / 'source')
        raw = read_files(out / 'raw', RAW)
        require(not (out / 'index.json').is_symlink(), 'indirect index')
        index = (out / 'index.json').read_bytes()
        validate(raw, index, results)
        if args.challenge:
            summary['readerRefusals'] = challenges(raw, index, results)
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
