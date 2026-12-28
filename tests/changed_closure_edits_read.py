#!/usr/bin/env python3
"""Read the targeted clean/incremental fixture; never invoke build tools or workers."""
import argparse
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE if (HERE / 'closure_manifest.py').is_file() else HERE.parent / 'tools'))
import closure_manifest as closure
import integrity
import review_transport as transport
from changed_closure_capsule import _project_clean_export

INDEX = 'closure-edits.json'
SCHEMA = 'zpoon.changed-closure.edits.v1'
READER_FILES = ('closure_manifest.py', 'closure_readback.py', 'integrity.py', 'lean_artifacts.py',
                'lean_owners.py', 'lean_header.py', 'offline_config.py', 'upgrade_identities.py',
                'review_transport.py', 'source_identity.py')
PHASES = ('base', 'warning-cleanup', 'audited-comment', 'proof-only', 'executable', 'comparator-only')
PROOF = 'lean/Zcash/Proof.lean'
SHARED = 'lean/Zcash/Shared.lean'
COMPARATOR = 'comparator.txt'
WARNING = b'module\nimport Zcash.Leaf\npublic theorem carried (n : Nat) : n = n := by\n  simpa using (rfl : n = n)\n'
FIXED = WARNING.replace(b'simpa using', b'exact')
COMMENT = FIXED + b'/- A comment in an input to the selected library. -/\n'
DEPENDENCY = (b'module\nimport Zcash.Leaf\nprivate theorem privateEq (n : Nat) : n = n := Eq.trans rfl rfl\n'
              b'public theorem carried (n : Nat) : n = n := privateEq n\n')
EDITS = {'warning-cleanup': (PROOF, FIXED), 'audited-comment': (PROOF, COMMENT), 'proof-only': (PROOF, DEPENDENCY),
         'executable': (SHARED, b'module\npublic def table : Nat := 19\n'), 'comparator-only': (COMPARATOR, b'int-eq\n')}
LIBRARY = ['Zcash.Shared', 'Zcash.Leaf', 'Zcash.Proof']
APP = 'Zcash.First'
AUDITOR = 'Zcash.Meta.CompilerLowering'
TARGET = 'first'
GROUPS = {'library', 'worker:' + APP, 'extra:' + AUDITOR}
BIN = 'workspace/lean/.lake/build/bin/' + TARGET
LEGACY_FIXTURE = {'archive': '426175fccdf7deec716903140968eb46f09c403f9f5988f5a1ca0a08246e1c32',
                  'manifest': 'be2ce6e7ee5f2d4ffcb7cb13e4b61c1cb18609deb2fc62c261765c7781e8c4c0',
                  'scope': 'Earlier native linkage, root additions/removals, stale private artifacts and input controls; not executed here.'}
require = transport.require


def identity(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}


def reader_members():
    helpers = HERE if (HERE / 'closure_manifest.py').is_file() else HERE.parent / 'tools'
    return {'reader/' + Path(__file__).name: Path(__file__).resolve(),
            'reader/changed_closure_capsule.py': HERE / 'changed_closure_capsule.py',
            **{'reader/' + name: helpers / name for name in READER_FILES}}


def inputs(row, store):
    return {path: store.find(key) for path, key in row.items()}


def compare(comparator, stdout, expected):
    if comparator == b'text-eq\n':
        ok = stdout == f'{expected}\n'.encode()
    elif comparator in (b'int-eq\n', b'int-ne\n'):
        ok = re.fullmatch(rb'[0-9]+\n', stdout) is not None and (int(stdout) == expected) == (comparator == b'int-eq\n')
    else:
        raise ValueError('unapproved comparator input')
    require(ok, 'comparator rejected associated worker stdout')


def qualifier(source, row, mode):
    values = {name: identity(source[name]) for name in ('case.json', COMPARATOR)}
    return closure.qualifier({TARGET: row['build'][TARGET]['products'][BIN]}, values, [TARGET],
                             [mode, TARGET], context={'profile': 'closure-edits-v1'})


def launches(root, rows, record, changed, relink, store):
    require(len(rows) >= 2 and [r['kind'] for r in rows[:2]] == ['locate-toolchain', 'compiler'],
            'missing pinned compiler observation')
    package = Path(rows[0]['cwd'])
    require(package.is_absolute() and package.name == 'lean', 'wrong producer cwd')
    for i, row in enumerate(rows):
        require(row['exit'] == 0 and row['cwd'] == str(package) and row['argv'], 'wrong producer launch')
        for stream in ('stdout', 'stderr', 'stdin'):
            if stream == 'stdin' and stream not in row:
                continue
            item = row[stream]
            require(item['name'] == f'{i:03d}.{row["kind"]}.{stream}.log' and
                    identity(root / item['name']) == {k: item[k] for k in ('bytes', 'sha256')}, 'wrong launch stream')
    prefix = Path((root / rows[0]['stdout']['name']).read_text().strip())
    version = (root / rows[1]['stdout']['name']).read_text().strip()
    require(rows[0]['argv'] == ['lake', 'env', 'lean', '--print-prefix'] and
            prefix.is_absolute() and rows[1]['argv'] == [str(prefix / 'bin/lean'), '--version'] and
            version == record['context']['audit']['compiler'], 'wrong Lean observation')
    name = str(prefix / 'bin/lake')
    lake = [name, *record['context']['audit']['commands'], 'build']
    groups = [('extra:' + AUDITOR, [AUDITOR]), ('library', LIBRARY), ('worker:' + APP, [APP])]
    selected = [(scope, roots) for scope, roots in groups if scope in changed]
    commands = []
    if selected:
        modules = sorted({m for _, roots in selected for m in roots})
        commands.append(('lake-build', [*lake, *('+' + m for m in modules)]))
    for scope, roots in selected:
        graph = scope.startswith('extra:')
        prefixes = [*record['context']['audit']['owned_prefixes'], *(roots if graph else [])]
        argv = [name, 'env', 'lean', '--run', 'Zcash/Meta/IntegrityExport.lean', '--', '--check-closure']
        if graph:
            argv.append('--graph-only')
        for module in roots:
            argv.extend(('--module', module))
        for owned in prefixes:
            argv.extend(('--owned-prefix', owned))
        commands.append(('graph' if graph else 'export', argv))
    if selected:
        commands.append(('verify-modules', None))
    if relink:
        commands.extend((('verify-generated-c', None), ('lake-build', [*lake, TARGET]), ('verify-link', None)))
    require(len(rows) == len(commands) + 2, 'wrong producer launch roster')
    exports = iter(selected)
    warnings = []
    for row, (kind, argv) in zip(rows[2:], commands, strict=True):
        require(row['kind'] == kind and (row['argv'] == argv if argv is not None else
                row['argv'][:4] == [name, 'env', 'lean', '--run'] and len(row['argv']) == 5 and
                Path(row['argv'][4]).name == 'LeanArtifactHashes.lean' and 'stdin' in row), 'wrong producer invocation')
        if kind in ('graph', 'export'):
            scope, _ = next(exports)
            _project_clean_export(root / row['stdout']['name'], package, prefix / 'lib/lean',
                                  store.get(record['audit'][scope]['object']), store)
        if kind == 'lake-build':
            for stream in ('stdout', 'stderr'):
                data = (root / row[stream]['name']).read_text()
                warning = re.search(r'^warning: Zcash/Proof\.lean:\d+:\d+:', data, re.MULTILINE)
                if warning and 'linter.unnecessarySimpa' in data[warning.start():]:
                    warnings.append('linter.unnecessarySimpa')
    return warnings, package


def observed(root, run, record, comparator, expected, package):
    require(run['exit'] == 0 and run['argv'] == [str(package / '.lake/build/bin' / TARGET)] and
             run['binary'] == record['build'][TARGET]['products'][BIN] and
             run['architectureArgv'] == ['/usr/bin/file', '-b', *run['argv']] and
             run['architectureExit'] == 0 and run['architectureStderr'] == '' and
             run['architectureStdout'].strip() == run['architecture'] and 'arm64' in run['architecture'],
             'different executed worker')
    stdout, stderr = (root / 'first.stdout.log').read_bytes(), (root / 'first.stderr.log').read_bytes()
    require(stderr == b'' and stderr.decode() == run['stderr'] and stdout.decode() == run['stdout'],
            'wrong associated runtime transcript')
    require(type(run['expected']) is int and run['expected'] == expected, 'different expected origin')
    compare(comparator, stdout, expected)
    return stdout


def associated_source(record, inventory, store):
    require(record['source'] == integrity.digest(inventory), 'different effective source identity')
    paths = inputs(inventory, store)
    config = record['context']['audit']['configuration']
    for name in closure.ROOT_CONFIG:
        require(config[name]['sha256'] == inventory[name.removeprefix('workspace/')], 'different fixture configuration')
    for row in record['audit'].values():
        for name, binding in row['files'].items():
            if name.startswith('workspace/lean/') and '/.lake/' not in name:
                require(binding['sha256'] == inventory[name.removeprefix('workspace/')], 'different bound Lean source')
    return paths


def check(root, pin):
    manifest = root / INDEX
    require(identity(manifest)['sha256'] == closure.seal(pin), 'different fixture edit index')
    index = transport.load(manifest)
    require(index.keys() == {'schema', 'files'} and index['schema'] == SCHEMA, 'bad fixture edit index')
    files = index['files']
    require(transport.archive_files(root) == files.keys() | {INDEX}, 'different fixture edit membership')
    selected = reader_members()
    require((root / 'reader').resolve() != HERE and {n for n in files if n.startswith('reader/')} == selected.keys() and
            all(files[n] == identity(path) for n, path in selected.items()), 'missing or changed independent bootstrap')
    for name, row in files.items():
        require(identity(root / transport.relative(name)) == closure.file_row(row), 'wrong fixture member: ' + name)
    cases = transport.load(root / 'cases.json')
    require(cases.keys() == {'schema', 'legacy', 'phases'} and cases['schema'] == SCHEMA and
            cases['legacy'] == LEGACY_FIXTURE and cases['phases'].keys() == set(PHASES), 'different exact phase roster')
    store = closure.Objects(root)
    prior, executions, outcomes, objects = None, {}, {}, set()
    for phase in PHASES:
        case = cases['phases'][phase]
        expected = 23 if phase in ('executable', 'comparator-only') else 13
        now = case['source']
        if prior is not None:
            old_source, old_clean, parent_path, parent_pin, parent_record, parent_export = prior
            changed = {k for k in now.keys() | old_source.keys() if now.get(k) != old_source.get(k)}
            path, raw = EDITS[phase]
            require(changed == {path} and store.find(now[path]).read_bytes() == raw, 'different phase source edit: ' + phase)
        records, effective, readings = {}, {}, {}
        modes = ('clean',) if phase == 'base' else ('cached',) if phase == 'comparator-only' else ('clean', 'cached')
        require(case.keys() == {'source', 'compact', *modes}, 'wrong phase mode roster: ' + phase)
        for mode in modes:
            key = phase + '-' + mode
            data = case[mode]
            record_path = root / (key + '.json')
            has_parent = mode == 'cached'
            base = {'base': parent_path, 'base_seal': parent_pin} if has_parent else {}
            rec, read, found, _ = closure.read(record_path, data['seal'], require_retained=True, **base)
            require(rec['selection']['library'] == LIBRARY and rec['selection']['applications'] == [APP] and
                    rec['selection']['targets'] == {TARGET: APP} and set(rec['audit']) == GROUPS, 'wrong targeted fixture roots')
            paths = associated_source(rec, now, store)
            comparator = paths[COMPARATOR].read_bytes()
            require(transport.load(paths['case.json']) == {'first': 13, 'afterExecutableEdit': 23}, 'different expected input')
            if phase == 'base':
                require(paths[PROOF].read_bytes() == WARNING and comparator == b'text-eq\n', 'different base sources')
            objects.update(found)
            logs = root / 'producer' / key
            changed_groups = GROUPS if not has_parent else ({'library', 'worker:' + APP} if phase == 'executable' else
                                                           set() if phase == 'comparator-only' else {'library'})
            changed_targets = {TARGET} if not has_parent or phase == 'executable' else set()
            if has_parent:
                for scope, wanted in (('audit', changed_groups), ('build', changed_targets)):
                    statuses = closure.selection(parent_record[scope], rec[scope])
                    require({k for k, s in statuses.items() if s == 'changed'} == wanted and
                            {k: r['status'] for k, r in rec['metrics']['selection'][scope].items()} == statuses,
                            f'wrong {scope} invalidation: {phase}')
            warning, package = launches(logs, rec['metrics']['launches'], rec, changed_groups, bool(changed_targets), store)
            require(bool(warning) == (phase == 'base'), 'wrong actual Lean warning disposition: ' + key)
            run = data['execution']
            if mode == 'clean' or phase == 'executable':
                require(run is not None, 'missing fresh observation: ' + key)
                stdout = observed(root / 'runtime' / key, run, rec, comparator, expected, package)
                executions[key] = (stdout, run['binary'])
            else:
                require(run is None, 'reused worker mislabeled as freshly executed')
                producer = 'executable-cached' if phase == 'comparator-only' else 'base-clean'
                stdout, binary = executions[producer]
                require(binary == rec['build'][TARGET]['products'][BIN], 'retained run no longer applies')
                compare(comparator, stdout, expected)
            use = 'execute' if run is not None else 'reconsume'
            require(data['qualification'] == qualifier(paths, rec, use), 'different qualification key')
            records[mode], effective[mode] = rec, read
            readings[mode] = {'effective': rec['effective'], 'source': rec['source'], 'qualification': data['qualification'],
                              'binary': rec['build'][TARGET]['products'][BIN], 'warning': bool(warning),
                              'observed': use, 'changedAudits': sorted(changed_groups), 'changedTargets': sorted(changed_targets)}
        objects.update(now.values())
        representative = records[modes[-1]]
        if len(modes) == 2:
            clean_record = records['clean']
            require(effective['clean'] == effective['cached'] and clean_record['retained'] == representative['retained'] and
                    clean_record['context'] == representative['context'] and clean_record['audit'] == representative['audit'],
                    'clean and incremental effective closure or companion bytes differ: ' + phase)
            clean_products, cached_products = (r['build'][TARGET]['products'] for r in (clean_record, representative))
            require(clean_products.keys() == cached_products.keys() and
                    all(value == cached_products[path] for path, value in clean_products.items()
                        if not path.endswith(('.trace', '.rsp'))), 'different clean link inputs/products: ' + phase)
        if phase in ('warning-cleanup', 'audited-comment', 'proof-only'):
            require(representative['build'] == parent_record['build'], 'proof-side edit changed worker binding')
            before = next(d for d in parent_export['declarations'] if d['name_text'] == 'carried')
            after = next(d for d in effective[modes[-1]]['declarations'] if d['name_text'] == 'carried')
            require(before['type'] == after['type'], 'proof edit changed the statement')
            if phase == 'audited-comment':
                require(effective[modes[-1]] == parent_export, 'comment changed the logical export')
            if phase == 'proof-only':
                require(before['proof_dependencies'] != after['proof_dependencies'], 'proof edit not reflected in export')
        if phase == 'executable':
            require(representative['build'][TARGET]['products'][BIN] != parent_record['build'][TARGET]['products'][BIN],
                    'executable edit did not change worker identity')
        if phase == 'comparator-only':
            for scope in ('audit', 'build'):
                require(representative[scope] == parent_record[scope], 'comparator invalidated build or proof')
            paths = inputs(now, store)
            clean = executions['executable-clean'][0]
            cached = executions['executable-cached'][0]
            for previous, mode, raw in ((records['cached'], 'cached', cached), (old_clean, 'clean', clean)):
                require(qualifier(paths, previous, 'reconsume') != qualifier(inputs(old_source, store), previous, 'reconsume'),
                        'changed comparator did not invalidate qualification')
                compare(paths[COMPARATOR].read_bytes(), raw, expected)
                readings[mode + 'Reconsumption'] = {'qualification': qualifier(paths, previous, 'reconsume'),
                                                      'binary': previous['build'][TARGET]['products'][BIN]}
            try:
                compare(b'int-ne\n', cached, expected)
            except ValueError as exc:
                require(str(exc) == 'comparator rejected associated worker stdout', 'wrong comparator control')
            else:
                raise ValueError('contradictory comparator accepted')
        compact = root / (phase + '-compact.json')
        require(closure.read_manifest(compact, case['compact']) == {**representative, 'base': None},
                'wrong compacted closure: ' + phase)
        prior = (now, records.get('clean'), compact, case['compact'], representative, effective[modes[-1]])
        outcomes[phase] = readings
    require({n for n in files if n.startswith('objects/')} == {str(closure.object_path(k)) for k in objects},
            'different fixture object closure')
    return {'result': 'verified', 'manifest': pin, 'legacy': LEGACY_FIXTURE, 'scope': 'bounded Lean fixture; no worker or compiler invoked by reader',
            'phases': outcomes, 'runtimeExecutedByReader': 0}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive', type=Path)
    p.add_argument('pin')
    a = p.parse_args()
    archive = a.archive.resolve()
    require(archive.name.endswith('.tar.xz') and archive.stat().st_size <= 185_000_000, 'invalid edit packet extent')
    with tempfile.TemporaryDirectory(prefix='zpoon-closure-edits-') as tmp:
        root = Path(tmp).resolve() / 'materialized'
        transport.unpack(archive, root, INDEX, a.pin)
        print(integrity.canonical_json(check(root, a.pin)).decode(), end='')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit('closure edit readback: ' + str(error))
