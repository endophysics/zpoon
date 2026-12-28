#!/usr/bin/env python3
"""Issue and independently read the selected real-compiler closure fixture."""
import argparse
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE if (HERE / 'closure_manifest.py').is_file() else HERE.parent / 'tools'))
import closure_manifest as closure
import integrity
import review_transport as transport

INDEX = 'closure-fixture.json'
SCHEMA = 'zpoon.changed-closure.fixture-evidence.v1'
READER_FILES = ('closure_manifest.py', 'closure_readback.py', 'integrity.py', 'lean_artifacts.py',
                'lean_owners.py', 'lean_header.py', 'offline_config.py', 'upgrade_identities.py',
                'review_transport.py', 'source_identity.py')
PHASES = {
    'base': (None, None, None, {'first': 13, 'second': 9, 'native': 7}),
    'warm': ('base', [], [], {}),
    'unrelated-comment': ('base', [], [], {}),
    'private-leaf': ('unrelated-comment', ['library', 'worker:Zcash.First'], ['first'],
                     {'first': 15, 'second': 9, 'native': 7}),
    'shared-table': ('private-leaf', ['library', 'worker:Zcash.First', 'worker:Zcash.Second'], ['first', 'second'],
                     {'first': 25, 'second': 19, 'native': 7}),
    'proof-and-premise': ('shared-table', ['library'], [], {}),
    'fixture-oracle-reader-reconsumed': ('proof-and-premise', [], [], {}),
    'linked-native-input': ('fixture-oracle-reader-reconsumed', [], ['native'], {'first': 25, 'second': 19, 'native': 11}),
    'compiler-substitution': ('linked-native-input', ['library', 'worker:Zcash.First'], ['first'],
                              {'first': 27, 'second': 19, 'native': 11}),
    'compiler-flags': ('compiler-substitution', ['library', 'extra:Zcash.Meta.CompilerLowering', 'worker:Zcash.First',
                                                  'worker:Zcash.Second', 'worker:Zcash.Native'], ['first', 'second', 'native'], {}),
    'added-removed-and-dedup': ('compiler-flags', ['library'], [], {'first': 27, 'native': 11}),
}
CONTROLS = {
    'wrong-base-seal': 'wrong closure manifest seal', 'missing-base': 'missing, wrong or cyclic closure base',
    'wrong-base': 'missing, wrong or cyclic closure base', 'missing.olean.private': 'missing or indirect dependency',
    'missing.ir': 'missing or indirect dependency', 'same-size-artifact-substitution': 'unchanged source has wrong artifact',
    'foreign-symlink': 'missing or indirect dependency', 'rehashed-missing-private': 'standalone audit is missing',
    'rehashed-incorrect-root': 'incomplete or stale root inventory',
}
require = transport.require


def identity(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}


def logs_members(directory, rows):
    for row in rows:
        for stream in ('stdout', 'stderr', 'stdin'):
            if stream in row:
                yield directory / row[stream]['name']


def issue(directory, archive):
    """Deduplicate all phase objects; preserve original manifests and causal streams."""
    started = time.monotonic()
    cases = transport.load(directory / 'cases.json')
    require(cases.keys() == PHASES.keys() | {'clean-full', 'controls'}, 'wrong issued case inventory')
    files = {'cases.json': directory / 'cases.json'}
    for name in PHASES:
        phase = directory / name
        for plan in ('closure', 'compact'):
            files[f'{plan}/{name}.json'] = phase / plan / closure.MANIFEST
        case = cases[name]
        record = closure.read_manifest(files[f'compact/{name}.json'], case['compact'])
        store = closure.Objects(phase / 'compact')
        _, objects = closure.effective(record, store, require_retained=True)
        for key in objects:
            files.setdefault(closure.object_path(key).as_posix(), store.find(key))
        for path in logs_members(phase / 'producer', record['metrics']['launches']):
            files[f'producer/{name}/{path.name}'] = path
        for target in case['executions']:
            for stream in ('stdout', 'stderr'):
                path = phase / f'runtime/{target}.{stream}.log'
                files[f'runtime/{name}/{path.name}'] = path
    for path in logs_members(directory / 'clean-original', cases['clean-full']['launches']):
        files['producer/clean-full/' + path.name] = path
    for target in cases['clean-full']['executions']:
        for stream in ('stdout', 'stderr'):
            path = directory / f'clean-runtime/{target}.{stream}.log'
            files['runtime/clean-full/' + path.name] = path
    for name in ('missing-retained.json', 'stale-rehashed.json'):
        files['controls/' + name] = directory / 'controls' / name
    files['reader/changed_closure_capsule.py'] = Path(__file__).resolve()
    for name in READER_FILES:
        files['reader/' + name] = HERE.parent / 'tools' / name
    final_files = {name: identity(path) for name, path in files.items()}
    # All objects are audit/source data; binaries are represented below solely
    # by launch records. Refuse Mach-O files, ELF binaries and nested archives.
    for path in files.values():
        with path.open('rb') as stream:
            magic = stream.read(4).hex()
        require(magic not in ('cffaedfe', 'feedfacf', 'cefaedfe', 'feedface', 'cafebabe', 'bebafeca', '7f454c46',
                              'fd377a58'), f'forbidden binary or nested archive: {path}')
    seal = transport.pack(archive, files, INDEX, integrity.canonical_json({'schema': SCHEMA, 'files': final_files}))
    require(archive.name.endswith('.tar.xz') and archive.stat().st_size <= closure.ARCHIVE_LIMIT, 'archive too large')
    return {'archive': str(archive), 'archive_sha256': transport.digest(archive), 'manifest_sha256': seal,
            'compressed_bytes': archive.stat().st_size, 'material_bytes': sum(row['bytes'] for row in final_files.values()),
            'issue_seconds': round(time.monotonic() - started, 6)}


def check_launches(root, name, rows, compiler=None):
    for i, row in enumerate(rows):
        require(type(row['exit']) is int and row['exit'] == 0 and isinstance(row['argv'], list) and row['argv'],
                f'{name}: failed or untyped launch')
        for stream in ('stdout', 'stderr', 'stdin'):
            if stream not in row:
                continue
            item = row[stream]
            require(item['name'] == f'{i:03d}.{row["kind"]}.{stream}.log' and
                    identity(root / 'producer' / name / item['name']) == {k: item[k] for k in ('bytes', 'sha256')},
                    f'{name}: invalid retained launch stream')
        if row['kind'] == 'compiler' and compiler is not None:
            require((root / 'producer' / name / row['stdout']['name']).read_text().strip() == compiler,
                    f'{name}: wrong compiler observation')


def check_runtime(root, name, rows, expected, build=None):
    require(rows.keys() == expected.keys(), f'{name}: incomplete runtime roster')
    for target, value in expected.items():
        row = rows[target]
        binary = closure.file_row(row['binary'])
        require(type(row['expected']) is int and row['expected'] == value and
                type(row['exit']) is int and row['exit'] == 0 and len(row['argv']) == 1 and
                Path(row['argv'][0]).name == target and row['stdout'] == f'{value}\n' and row['stderr'] == '',
                f'{name}: contradictory typed runtime behavior for {target}')
        if build is not None:
            path = f'workspace/lean/.lake/build/bin/{target}'
            require(binary == build[target]['products'][path], f'{name}: not the selected native artifact')
        for stream in ('stdout', 'stderr'):
            require((root / f'runtime/{name}/{target}.{stream}.log').read_text() == row[stream],
                    f'{name}: mismatched raw runtime stream')


def read(root, expected):
    started = time.monotonic()
    index = root / INDEX
    require(identity(index)['sha256'] == closure.seal(expected), 'wrong fixture role seal')
    issued = transport.load(index)
    require(issued.keys() == {'schema', 'files'} and issued['schema'] == SCHEMA, 'wrong fixture role schema')
    require(transport.archive_files(root) == issued['files'].keys() | {INDEX}, 'unexpected fixture members')
    for name, row in issued['files'].items():
        require(identity(root / transport.relative(name)) == closure.file_row(row), f'wrong fixture member: {name}')
    cases = transport.load(root / 'cases.json')
    require(cases.keys() == PHASES.keys() | {'clean-full', 'controls'}, 'wrong exact case roster')
    store = closure.Objects(root)
    records, exports, objects, outcomes = {}, {}, set(), {}
    for name, (parent, audit, build, expected_runtime) in PHASES.items():
        case = cases[name]
        original = closure.read_manifest(root / f'closure/{name}.json', case['closure'])
        compact = closure.read_manifest(root / f'compact/{name}.json', case['compact'])
        require(compact == {**original, 'base': None} and
                original['base'] == (None if parent is None else cases[parent]['compact']),
                f'{name}: wrong original producer/base identity')
        export, members = closure.effective(compact, store, require_retained=True)
        objects.update(members)
        records[name], exports[name] = original, export
        check_launches(root, name, original['metrics']['launches'], original['context']['audit']['compiler'])
        check_runtime(root, name, case['executions'], expected_runtime, original['build'])
        status = original['metrics']['selection']
        if parent is not None:
            for space, changed in (('audit', audit), ('build', build)):
                require({key for key, row in status[space].items() if row['status'] in {'added', 'changed'}} == set(changed)
                        and {key: row['status'] for key, row in status[space].items()} ==
                        closure.selection(records[parent][space], original[space]), f'{name}: wrong {space} changes')
                require(set(original['tombstones'][space]) == records[parent][space].keys() - original[space].keys(),
                        f'{name}: wrong tombstones')
        outcomes[name] = {'observations': len(expected_runtime), 'reused_audits': sum(
            row['status'] == 'unchanged-reused' for row in status['audit'].values()),
            'effective': original['effective'], 'status': 'passed'}
    require({name for name in issued['files'] if name.startswith('objects/')} ==
            {closure.object_path(key).as_posix() for key in objects}, 'stale and unreferenced closure objects')
    require(exports['base'] == exports['warm'] == exports['unrelated-comment'] and
            records['base']['source'] == records['warm']['source'] != records['unrelated-comment']['source'],
            'reuse relabeled original global source identity')
    require(cases['proof-and-premise']['qualifies'] != cases['fixture-oracle-reader-reconsumed']['qualifies'] and
            cases['fixture-oracle-reader-reconsumed']['reconsumption'] == {'producer': 'shared-table', 'expected': [25, 19, 7]} and
            not cases['fixture-oracle-reader-reconsumed']['executions'], 'false qualification reconsumption')
    final = records['added-removed-and-dedup']
    clean = cases['clean-full']
    require(clean['source'] == final['source'] and clean['effective'] == final['effective'], 'wrong independent clean oracle')
    check_launches(root, 'clean-full', clean['launches'], final['context']['audit']['compiler'])
    check_runtime(root, 'clean-full', clean['executions'], PHASES['added-removed-and-dedup'][3])
    outcomes['clean-full'] = {'observations': len(clean['executions']), 'effective': clean['effective'], 'status': 'passed'}
    require(cases['controls'].keys() == CONTROLS.keys(), 'wrong adversarial roster')
    for key, reason in CONTROLS.items():
        require(reason in cases['controls'][key], 'control rejected for unrelated reason: ' + key)
        outcomes[key] = {'status': 'rejected at the intended boundary'}
    for path, key in (('missing-retained.json', 'rehashed-missing-private'), ('stale-rehashed.json', 'rehashed-incorrect-root')):
        failed = transport.load(root / 'controls' / path)
        try:
            closure.effective(failed, store, require_retained=True)
        except ValueError as exc:
            require(CONTROLS[key] in str(exc), f'{key}: did not reach semantic boundary')
        else:
            raise ValueError(f'{key}: rehashed contradictory record was accepted')
    return {'manifest_sha256': expected, 'schema': SCHEMA, 'cases': outcomes, 'runtime_executed_now': 0,
            'detached_readback_seconds': round(time.monotonic() - started, 6),
            'claim_scope': 'pinned compiler fixture and registered native input; not full selected-pair qualification'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    pack = commands.add_parser('issue')
    pack.add_argument('producer', type=Path)
    pack.add_argument('archive', type=Path)
    verify = commands.add_parser('verify')
    verify.add_argument('archive', type=Path)
    verify.add_argument('destination', type=Path)
    verify.add_argument('--manifest-sha256', required=True)
    args = parser.parse_args()
    if args.command == 'issue':
        result = issue(args.producer.absolute(), args.archive.absolute())
    else:
        archive = args.archive.absolute()
        require(archive.name.endswith('.tar.xz') and archive.stat().st_size <= closure.ARCHIVE_LIMIT,
                'invalid compressed fixture transport')
        destination = args.destination.absolute()
        transport.unpack(archive, destination, INDEX, closure.seal(args.manifest_sha256))
        result = read(destination, args.manifest_sha256)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError) as exc:
        sys.exit(f'closure fixture readback blocked: {exc}')
