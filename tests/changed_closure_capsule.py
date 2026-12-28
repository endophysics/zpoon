#!/usr/bin/env python3
"""Issue and read the selected compiler fixture using an independent trusted reader."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
TOOLS = HERE if (HERE / 'closure_manifest.py').is_file() else HERE.parent / 'tools'
sys.path.insert(0, str(TOOLS))
import closure_manifest as closure
import integrity
import review_transport as transport

INDEX = 'closure-fixture.json'
SCHEMA = 'zpoon.changed-closure.fixture-evidence.v2'
READER_FILES = ('closure_manifest.py', 'closure_readback.py', 'integrity.py', 'lean_artifacts.py',
                'lean_owners.py', 'lean_header.py', 'offline_config.py', 'upgrade_identities.py',
                'review_transport.py', 'source_identity.py')
_RECONSUMED = 'fixture-oracle-reader-reconsumed'
_RUNTIME_PRODUCER = 'shared-table'
_FINAL = 'added-removed-and-dedup'
_FINAL_LIBRARY = ('Zcash.Shared', 'Zcash.Leaf', 'Zcash.CopyA', 'Zcash.CopyB')
_FINAL_WORKERS = {'first': 'Zcash.First', 'native': 'Zcash.Native'}
_CLEAN = 'clean-full'
_CLEAN_SEQUENCE = f'{_CLEAN}: wrong launch sequence'
_CLEAN_WORKER = f'{_CLEAN}: contradictory declarations for {_FINAL_WORKERS["native"]}'
PHASES = {
    'base': (None, None, None, {'first': 13, 'second': 9, 'native': 7}),
    'warm': ('base', [], [], {}),
    'unrelated-comment': ('base', [], [], {}),
    'private-leaf': ('unrelated-comment', ['library', 'worker:Zcash.First'], ['first'],
                     {'first': 15, 'second': 9, 'native': 7}),
    _RUNTIME_PRODUCER: ('private-leaf', ['library', 'worker:Zcash.First', 'worker:Zcash.Second'], ['first', 'second'],
                        {'first': 25, 'second': 19, 'native': 7}),
    'proof-and-premise': (_RUNTIME_PRODUCER, ['library'], [], {}),
    _RECONSUMED: ('proof-and-premise', [], [], {}),
    'linked-native-input': (_RECONSUMED, [], ['native'], {'first': 25, 'second': 19, 'native': 11}),
    'compiler-substitution': ('linked-native-input', ['library', 'worker:Zcash.First'], ['first'],
                              {'first': 27, 'second': 19, 'native': 11}),
    'compiler-flags': ('compiler-substitution', ['library', 'extra:Zcash.Meta.CompilerLowering', 'worker:Zcash.First',
                                                  'worker:Zcash.Second', 'worker:Zcash.Native'], ['first', 'second', 'native'], {}),
    _FINAL: ('compiler-flags', ['library'], [], {'first': 27, 'native': 11}),
}
_INPUTS = ('case.json', 'reference.py', 'reader.py')
_COMPARATOR_CONTROL = 'comparator-only-rejection'
_CONTROL_READER = 'controls/comparator/reader.py'
_REJECTING_READER = b'def compare(x, expected):\n    return type(x) is int and x != expected\n'

CONTROLS = {
    'wrong-base-seal': 'wrong closure manifest seal', 'missing-base': 'missing, wrong or cyclic closure base',
    'wrong-base': 'missing, wrong or cyclic closure base', 'missing.olean.private': 'missing or indirect dependency',
    'missing.ir': 'missing or indirect dependency', 'same-size-artifact-substitution': 'unchanged source has wrong artifact',
    'foreign-symlink': 'missing or indirect dependency', 'rehashed-missing-private': 'standalone audit is missing',
    'rehashed-incorrect-root': 'incomplete or stale root inventory',
    _COMPARATOR_CONTROL: f'{_RECONSUMED}: comparator rejected stdout for first',
}
require = transport.require


def identity(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}


def _qualification_files(phase):
    expected, revised = {}, False
    current = phase
    while current is not None:
        parent, _, _, runtime = PHASES[current]
        expected = expected or runtime
        revised |= current == _RECONSUMED
        current = parent
    return expected, {
        'case.json': integrity.canonical_json({'expected': [
            value if revised else f'{value}\n' for value in expected.values()]}),
        'reference.py': (b'def observe(x):\n    return int(x)\n' if revised else
                         b'def observe(x):\n    return x\n'),
        'reader.py': (b'def compare(x, expected):\n    return type(x) is int and x == expected\n' if revised else
                      b'def compare(x, expected):\n    return x == expected\n'),
    }


def _bytes_identity(data):
    return {'bytes': len(data), 'sha256': sha256(data).hexdigest()}


class _Qualification:
    def __init__(self, phase, directory, *, comparator=None):
        self.phase = phase
        roster, approved = _qualification_files(phase)
        inputs = {}
        for name in _INPUTS:
            path = comparator if comparator is not None and name == 'reader.py' else directory / name
            transport.regular(path)
            data = path.read_bytes()
            require(data == approved[name] or
                    (phase == _RECONSUMED and name == 'reader.py' and data == _REJECTING_READER),
                    f'{phase}: unapproved qualification input: {name}')
            inputs[name] = data
        self.files = {name: _bytes_identity(data) for name, data in inputs.items()}
        self.expected = dict(zip(roster, json.loads(inputs['case.json'])['expected'], strict=True))
        # Interpret only the exact byte strings selected above, never import an
        # input file or give it access to the reader's globals or filesystem.
        for filename, function in (('reference.py', 'observe'), ('reader.py', 'compare')):
            scope = {'__builtins__': {'int': int, 'type': type}}
            exec(compile(inputs[filename], filename, 'exec', dont_inherit=True), scope)
            setattr(self, function, scope[function])

    def workers(self, build):
        require(build.keys() == self.expected.keys(), f'{self.phase}: wrong qualification worker roster')
        return {target: closure.file_row(build[target]['products'][f'workspace/lean/.lake/build/bin/{target}'])
                for target in self.expected}

    def key(self, build, *, families=None):
        targets = list(self.expected)
        command = (['reconsume-bound-stdout', _RUNTIME_PRODUCER] if self.phase == _RECONSUMED else
                   ['execute-registered-worker'])
        return closure.qualifier(self.workers(build), self.files, targets if families is None else families,
                                 [*command, *targets], context={'profile': 'compiler-fixture-v2'})

    def consume(self, target, stdout):
        value = self.observe(stdout.decode('utf-8'))
        require(self.compare(value, self.expected[target]) is True,
                f'{self.phase}: comparator rejected stdout for {target}')
        return value

    def replay(self, runtime, original, build):
        workers = self.workers(build)
        require(original.keys() == workers.keys(), f'{self.phase}: wrong original runtime roster')
        observations = {}
        for target, worker in workers.items():
            row = original[target]
            path = runtime / f'{target}.stdout.log'
            transport.regular(path)
            stdout = path.read_bytes()
            require(row['binary'] == worker and stdout == row['stdout'].encode('utf-8'),
                    f'{self.phase}: original transcript or worker identity differs for {target}')
            observations[target] = {'binary': worker, 'stdout': _bytes_identity(stdout),
                                    'observed': self.consume(target, stdout), 'expected': self.expected[target]}
        return {'producer': _RUNTIME_PRODUCER, 'observations': observations}


def _check_reused_workers(current, previous, original):
    require(current['build'] == previous['build'] == original['build'] and
            [row['kind'] for row in current['metrics']['launches']] == ['locate-toolchain', 'compiler'],
            f'{_RECONSUMED}: worker rebuilt or original worker no longer applies')


def _expect_rejection(action, reason):
    try:
        action()
    except ValueError as exc:
        require(reason in str(exc), f'wrong rejection boundary: {exc}')
        return str(exc)
    raise ValueError(f'negative control accepted: {reason}')


def _comparator_rejection(inputs, reader, working, runtime, original, build):
    rejected = _Qualification(_RECONSUMED, inputs, comparator=reader)
    require(rejected.files['reader.py'] == _bytes_identity(_REJECTING_READER) and
            rejected.key(build) != working.key(build), 'comparator-only control did not change the reader/key')
    return _expect_rejection(lambda: rejected.replay(runtime, original, build), CONTROLS[_COMPARATOR_CONTROL])


def _reader_members():
    return {'reader/changed_closure_capsule.py': Path(__file__).resolve(),
            **{'reader/' + name: TOOLS / name for name in READER_FILES}}


def logs_members(directory, rows):
    for row in rows:
        for stream in ('stdout', 'stderr', 'stdin'):
            if stream in row:
                yield directory / row[stream]['name']


def issue(directory, archive):
    """Deduplicate all phase objects; preserve original manifests and causal streams."""
    started = time.monotonic()
    cases = transport.load(directory / 'cases.json')
    require(cases.keys() == PHASES.keys() | {_CLEAN, 'controls'}, 'wrong issued case inventory')
    files = {'cases.json': directory / 'cases.json'}
    for name in PHASES:
        phase = directory / name
        for plan in ('closure', 'compact'):
            files[f'{plan}/{name}.json'] = phase / plan / closure.MANIFEST
        case = cases[name]
        for input_name in _INPUTS:
            files[f'qualification/{name}/{input_name}'] = phase / 'qualification' / input_name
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
    for path in logs_members(directory / 'clean-original', cases[_CLEAN]['launches']):
        files[f'producer/{_CLEAN}/{path.name}'] = path
    for target in cases[_CLEAN]['executions']:
        for stream in ('stdout', 'stderr'):
            path = directory / f'clean-runtime/{target}.{stream}.log'
            files[f'runtime/{_CLEAN}/{path.name}'] = path
    for name in ('missing-retained.json', 'stale-rehashed.json'):
        files['controls/' + name] = directory / 'controls' / name
    files[_CONTROL_READER] = directory / _CONTROL_READER
    files.update(_reader_members())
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


def check_runtime(root, name, rows, expected, build=None, *, qualification=None):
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
            raw = (root / f'runtime/{name}/{target}.{stream}.log').read_bytes()
            require(raw == row[stream].encode('utf-8'), f'{name}: mismatched raw runtime stream')
            if stream == 'stdout' and qualification is not None:
                qualification.consume(target, raw)


def _project_clean_export(path, package, toolchain_lib, group, store):
    raw = integrity.strict_json(path.read_text(encoding='utf-8'), path)
    scope = ', '.join(group['requested_modules'])
    header = {k: group[k] for k in ('toolchain', 'requested_modules', 'owned_prefixes',
                                   'dependency_modules', 'axiom_modules')}
    header['schema'] = integrity.LEAN_EXPORT_SCHEMA
    require(isinstance(raw, dict) and raw.keys() == header.keys() | {
        'resolved_artifacts', 'toolchain_lib', 'modules', 'declarations', 'integrity_violations'
    } and all(raw[k] == v for k, v in header.items()), f'{_CLEAN}: wrong exporter scope for {scope}')
    _, builtin = integrity._resolved_module_owners(
        package, raw, header['owned_prefixes'], {}, recorded_toolchain_lib=toolchain_lib)
    graph = {row['module']: row for row in raw['modules']}
    require(graph.keys() == group['modules'].keys(), f'{_CLEAN}: wrong module roster for {scope}')

    # Compare each invocation before merging: library/worker overlap must not
    # hide a missing declaration, import, or trust record in a clean stream.
    declaration_error = f'{_CLEAN}: contradictory declarations for {scope}'
    require(isinstance(raw['declarations'], list), declaration_error)
    declarations = {row['name_text']: row for row in raw['declarations']}
    require(len(declarations) == len(raw['declarations']), declaration_error)
    violations = []
    for module, key in group['modules'].items():
        item = store.get(key)
        require(item['module'] == graph[module], f'{_CLEAN}: contradictory module record for {module}')
        for row in item['declarations']:
            name = row['name_text']
            require(integrity.canonical_json(declarations.pop(name, None)) == integrity.canonical_json(row),
                    declaration_error)
            violations.extend({'declaration': name, 'violation': violation}
                              for violation in row['integrity_violations'])
    require(not declarations, declaration_error)
    require(isinstance(raw['integrity_violations'], list) and
            sorted(map(integrity.canonical_json, raw['integrity_violations'])) ==
            sorted(map(integrity.canonical_json, violations)), f'{_CLEAN}: contradictory trust inventory for {scope}')
    raw['modules'] = [row for name, row in graph.items() if name not in builtin]
    return raw


def _check_clean(root, clean, final, incremental, store):
    selection = final['selection']
    library, applications = list(_FINAL_LIBRARY), list(_FINAL_WORKERS.values())
    auditor = 'Zcash.Meta.CompilerLowering'
    require(selection['library'] == library and selection['applications'] == applications and
            selection['extra'] == [auditor] and selection['targets'] == _FINAL_WORKERS,
            f'{_CLEAN}: wrong selected oracle roots')
    scopes = {'library': library, **{'worker:' + name: [name] for name in applications}}
    kinds = ['locate-toolchain', 'compiler', 'provider', 'lake-build', *('full-export' for _ in scopes)]
    rows = clean['launches']
    require(isinstance(rows, list) and len(rows) == len(kinds), _CLEAN_SEQUENCE)
    package = Path(rows[0]['cwd'])
    require(package.is_absolute() and '..' not in package.parts and package.parts[-2:] == ('clean', 'lean') and
            all({'stdout', 'stderr', 'cwd', 'kind', 'argv', 'exit'} <= row.keys() and 'stdin' not in row and
                row['kind'] == kind and row['cwd'] == str(package) for row, kind in zip(rows, kinds, strict=True)),
            _CLEAN_SEQUENCE)

    logs = root / 'producer' / _CLEAN
    audit = final['context']['audit']
    flags = ['--no-cache', '--rehash', '--fail-fast', '--no-ansi']
    owned_prefixes = list(integrity.OWNED_PREFIXES)
    require(audit['commands'] == flags and audit['owned_prefixes'] == owned_prefixes and
            audit['excluded'] == [] and audit['packages'] == {}, f'{_CLEAN}: wrong selected oracle configuration')
    check_launches(root, _CLEAN, rows, audit['compiler'])
    require(set(logs.iterdir()) == set(logs_members(logs, rows)), f'{_CLEAN}: wrong stream roster')
    prefix = Path((logs / rows[0]['stdout']['name']).read_text(encoding='utf-8').strip())
    require(prefix.is_absolute() and '..' not in prefix.parts, _CLEAN_SEQUENCE)
    lake = str(prefix / 'bin/lake')
    provider_src, provider_obj = closure.provider_paths(final['build']['native']['registration'])
    require((provider_src, provider_obj) == ('workspace/lean/provider.c', 'workspace/lean/.lake/build/native/provider.o'),
            f'{_CLEAN}: wrong selected native provider')
    commands = [
        ['lake', 'env', 'lean', '--print-prefix'],
        [str(prefix / 'bin/lean'), '--version'],
        [str(prefix / 'bin/clang'), '-O2', '-nostdinc', '-c', str(package / 'provider.c'),
         '-o', str(package / '.lake/build/native/provider.o')],
        [lake, *flags, 'build', *('+' + module for module in (*library, auditor)), *_FINAL_WORKERS],
    ]
    for modules in scopes.values():
        command = [lake, 'env', 'lean', '--run', 'Zcash/Meta/IntegrityExport.lean', '--', '--check-closure']
        for module in modules:
            command.extend(('--module', module))
        for owned in owned_prefixes:
            command.extend(('--owned-prefix', owned))
        commands.append(command)
    require(all(row['argv'] == argv for row, argv in zip(rows, commands, strict=True)), _CLEAN_SEQUENCE)

    exports = {key: _project_clean_export(logs / row['stdout']['name'], package, prefix / 'lib/lean',
                                         store.get(final['audit'][key]['object']), store)
               for key, row in zip(scopes, rows[4:], strict=True)}
    full = integrity.merge_selected_environment(exports['library'],
                                                ((name, exports['worker:' + name]) for name in applications))
    digest = integrity.digest(full)
    require(full == incremental and digest == clean['effective'] == final['effective'] and
            clean['source'] == final['source'], f'{_CLEAN}: wrong independent clean oracle')
    check_runtime(root, _CLEAN, clean['executions'], PHASES[_FINAL][3])
    require(all(row['argv'] == [str(package / '.lake/build/bin' / target)]
                for target, row in clean['executions'].items()), f'{_CLEAN}: worker outside clean launch scope')
    return digest


def read(root, expected):
    started = time.monotonic()
    index = root / INDEX
    require(identity(index)['sha256'] == closure.seal(expected), 'wrong fixture role seal')
    issued = transport.load(index)
    require(issued.keys() == {'schema', 'files'} and issued['schema'] == SCHEMA, 'wrong fixture role schema')
    require(transport.archive_files(root) == issued['files'].keys() | {INDEX}, 'unexpected fixture members')
    readers = _reader_members()
    require((root / 'reader').resolve() != HERE and
            {name for name in issued['files'] if name.startswith('reader/')} == readers.keys() and
            all(issued['files'][name] == identity(path) for name, path in readers.items()),
            'use the independently selected fixture reader and helpers')
    require({name for name in issued['files'] if name.startswith('qualification/')} ==
            {f'qualification/{phase}/{name}' for phase in PHASES for name in _INPUTS},
            'wrong qualification input inventory')
    for name, row in issued['files'].items():
        require(identity(root / transport.relative(name)) == closure.file_row(row), f'wrong fixture member: {name}')
    cases = transport.load(root / 'cases.json')
    require(cases.keys() == PHASES.keys() | {_CLEAN, 'controls'}, 'wrong exact case roster')
    store = closure.Objects(root)
    records, exports, objects, outcomes = {}, {}, set(), {}
    comparator_failure = None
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
        inputs = root / 'qualification' / name
        qualification = _Qualification(name, inputs)
        key = qualification.key(original['build'])
        require(case['qualifies'] == key, f'{name}: wrong qualification key')
        check_launches(root, name, original['metrics']['launches'], original['context']['audit']['compiler'])
        check_runtime(root, name, case['executions'], expected_runtime, original['build'],
                      qualification=qualification)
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
            'effective': original['effective'], 'qualifies': key, 'status': 'passed'}
        if name == _RECONSUMED:
            _check_reused_workers(original, records[parent], records[_RUNTIME_PRODUCER])
            runtime = root / 'runtime' / _RUNTIME_PRODUCER
            executions = cases[_RUNTIME_PRODUCER]['executions']
            reconsumption = qualification.replay(runtime, executions, original['build'])
            require(case['reconsumption'] == reconsumption, f'{name}: wrong reconsumption receipt')
            outcomes[name]['reconsumed_observations'] = len(reconsumption['observations'])
            comparator_failure = _comparator_rejection(inputs, root / _CONTROL_READER, qualification,
                                                       runtime, executions, original['build'])
    require({name for name in issued['files'] if name.startswith('objects/')} ==
            {closure.object_path(key).as_posix() for key in objects}, 'stale and unreferenced closure objects')
    require(exports['base'] == exports['warm'] == exports['unrelated-comment'] and
            records['base']['source'] == records['warm']['source'] != records['unrelated-comment']['source'],
            'reuse relabeled original global source identity')
    require(cases['controls'][_COMPARATOR_CONTROL] == comparator_failure, 'wrong comparator-only control receipt')
    clean = cases[_CLEAN]
    digest = _check_clean(root, clean, records[_FINAL], exports[_FINAL], store)
    outcomes[_CLEAN] = {'observations': len(clean['executions']), 'effective': digest, 'status': 'passed'}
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


def _unpack(archive, destination, expected):
    require(archive.name.endswith('.tar.xz') and archive.stat().st_size <= closure.ARCHIVE_LIMIT,
            'invalid compressed fixture transport')
    transport.unpack(archive, destination, INDEX, closure.seal(expected))


def _check_resealed(archive, expected):
    """Attack a private extraction and call the ordinary reader with each new seal."""
    with TemporaryDirectory() as work:
        root = Path(work).resolve() / 'issued'
        _unpack(archive, root, expected)
        index = root / INDEX
        issued = transport.load(index)
        cases_path = root / 'cases.json'
        require(identity(cases_path) == issued['files']['cases.json'], 'wrong original cases receipt')
        cases = transport.load(cases_path)

        def reseal_and_reject(reason):
            cases_path.write_bytes(integrity.canonical_json(cases))
            issued['files']['cases.json'] = identity(cases_path)
            index.write_bytes(integrity.canonical_json(issued))
            seal = identity(index)['sha256']
            return {'manifest_sha256': seal, 'rejection': _expect_rejection(lambda: read(root, seal), reason)}

        clean = cases[_CLEAN]
        launches = clean['launches']
        logs = root / 'producer' / _CLEAN
        names = [path.relative_to(root).as_posix() for path in logs_members(logs, launches)]
        streams = {name: issued['files'].pop(name) for name in names}
        original_logs = root.parent / 'clean-original'
        logs.rename(original_logs)
        clean['launches'] = []
        results = {'rehashed-missing-clean-launches': reseal_and_reject(_CLEAN_SEQUENCE)}
        original_logs.rename(logs)
        issued['files'].update(streams)
        clean['launches'] = launches

        worker = launches[-1]
        stdout = worker['stdout']
        path = logs / stdout['name']
        original = path.read_bytes()
        export = integrity.strict_json(original.decode('utf-8'), path)
        require(export['requested_modules'] == [_FINAL_WORKERS['native']] and export['declarations'],
                'wrong original clean worker observation')
        export['declarations'] = []
        path.write_bytes(integrity.canonical_json(export))
        name = path.relative_to(root).as_posix()
        issued['files'][name] = altered = identity(path)
        worker['stdout'] = {'name': stdout['name'], **altered}
        results['rehashed-contradictory-clean-worker'] = reseal_and_reject(_CLEAN_WORKER)
        path.write_bytes(original)
        issued['files'][name] = streams[name]
        worker['stdout'] = stdout

        case = cases[_RECONSUMED]
        case['qualifies'] = '0' * 64
        results['rehashed-zero-qualification-key'] = reseal_and_reject(f'{_RECONSUMED}: wrong qualification key')
        control = root / _CONTROL_READER
        require(identity(control) == issued['files'][_CONTROL_READER], 'wrong original comparator control')
        inputs = root / 'qualification' / _RECONSUMED
        comparator = inputs / 'reader.py'
        comparator.write_bytes(control.read_bytes())
        issued['files'][f'qualification/{_RECONSUMED}/reader.py'] = identity(comparator)
        build = closure.read_manifest(root / f'closure/{_RECONSUMED}.json', case['closure'])['build']
        case['qualifies'] = _Qualification(_RECONSUMED, inputs).key(build)
        results[_COMPARATOR_CONTROL] = reseal_and_reject(CONTROLS[_COMPARATOR_CONTROL])
        return results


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
    adversarial = commands.add_parser('verify-resealed')
    adversarial.add_argument('archive', type=Path)
    adversarial.add_argument('--manifest-sha256', required=True)
    args = parser.parse_args()
    if args.command == 'issue':
        result = issue(args.producer.absolute(), args.archive.absolute())
    elif args.command == 'verify':
        destination = args.destination.absolute()
        _unpack(args.archive.absolute(), destination, args.manifest_sha256)
        result = read(destination, args.manifest_sha256)
    else:
        result = _check_resealed(args.archive.absolute(), args.manifest_sha256)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError) as exc:
        sys.exit(f'closure fixture readback blocked: {exc}')
