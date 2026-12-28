"""Pinned compiler and native-link changed closure qualifications.

Run explicitly: python3 -B tests/changed_closure_fixture.py FRESH_OUTPUT
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tools'), str(ROOT / 'tests')]
import changed_closure as closure
import changed_closure_capsule as evidence
import closure_manifest as manifest
import integrity
import review_transport as transport

LIBRARY = ['Zcash.Shared', 'Zcash.Leaf', 'Zcash.Proof']
WORKERS = ['Zcash.First', 'Zcash.Second', 'Zcash.Native']
TARGETS = ['first', 'second', 'native']
PROVIDERS = {'native': closure.Provider(('lean/provider.c',), 'lean/.lake/build/native/provider.o')}
FILES = {
    'lean/lean-toolchain': 'leanprover/lean4:v4.37.1\n',
    'lean/lake-manifest.json': '{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"closureFixture","lakeDir":".lake","fixedToolchain":false}\n',
    'lean/lakefile.toml': '''name = "closureFixture"
[[lean_lib]]
name = "Zcash"
[[lean_exe]]
name = "first"
root = "Zcash.First"
[[lean_exe]]
name = "second"
root = "Zcash.Second"
[[lean_exe]]
name = "native"
root = "Zcash.Native"
moreLinkArgs = [".lake/build/native/provider.o"]
''',
    'lean/Zcash/Shared.lean': 'module\npublic def table : Nat := 9\n',
    'lean/Zcash/Leaf.lean': 'module\nprivate def internal : Nat := 4\npublic def leaf : Nat := internal\n',
    'lean/Zcash/Proof.lean': 'module\nimport Zcash.Leaf\npublic theorem carried (n : Nat) : n = n := rfl\n',
    'lean/Zcash/First.lean': 'module\nimport Zcash.Shared\nimport Zcash.Leaf\npublic def main : IO Unit := IO.println (leaf + table)\n',
    'lean/Zcash/Second.lean': 'module\nimport Zcash.Shared\npublic def main : IO Unit := IO.println table\n',
    'lean/Zcash/Native.lean': 'module\n@[extern "fixture_provider"] opaque provider : Unit → UInt32\npublic def main : IO Unit := IO.println (provider ())\n',
    'lean/provider.c': 'unsigned int fixture_provider(void *unused) { (void)unused; return 7; }\n',
    'README': 'Bounded deterministic compiler fixture\n',
}


def initialize(root):
    for name, text in FILES.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    for name in ('CompilerLowering.lean', 'IntegrityExport.lean'):
        path = Path('lean/Zcash/Meta') / name
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, root / path)


def source(root):
    return integrity.digest({p.relative_to(root).as_posix(): transport.digest(p)
                             for p in root.rglob('*') if p.is_file() and '.lake' not in p.relative_to(root).parts})


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def write(path, value):
    with path.open('xb') as stream:
        stream.write(integrity.canonical_json(value))


def observe(root, targets, expected, raw):
    require(len(targets) == len(expected), 'wrong selected runtime fixture roster')
    observations = {}
    raw.mkdir()
    for target, value in zip(targets, expected, strict=True):
        binary = root / 'lean/.lake/build/bin' / target
        argv = [str(binary)]
        result = subprocess.run(argv, cwd=root, capture_output=True, timeout=5)
        (raw / (target + '.stdout.log')).write_bytes(result.stdout)
        (raw / (target + '.stderr.log')).write_bytes(result.stderr)
        require(result.returncode == 0 and result.stderr == b'' and result.stdout == f'{value}\n'.encode(),
                f'wrong observed worker behavior: {target}: {result.stdout!r} {result.stderr!r}')
        observations[target] = {'binary': {'sha256': transport.digest(binary), 'bytes': binary.stat().st_size},
                                'argv': argv, 'exit': result.returncode, 'stdout': result.stdout.decode(),
                                'stderr': result.stderr.decode(), 'expected': value}
    return observations


def run(directory, resume=None):
    if resume is None:
        directory.mkdir()
    root = directory / 'fixture'
    if resume is None:
        initialize(root)
    cases = {}
    lib, apps, targets = LIBRARY, WORKERS, TARGETS

    def phase(name, *, parent=None, expected=None, audit=(), build=(), removed=()):
        case = directory / name
        capsule = case / 'closure'
        path = capsule / manifest.MANIFEST
        base = {} if parent is None else dict(base=parent[0], base_seal=parent[1])
        recalled = resume is not None and name in resume
        input_dir = case / 'qualification'
        _, inputs = evidence._qualification_files(name)
        if not recalled:
            case.mkdir()
            input_dir.mkdir()
        for filename, data in inputs.items():
            (root / filename).write_bytes(data)
            if not recalled:
                shutil.copyfile(root / filename, input_dir / filename)
        qualification = evidence._Qualification(name, input_dir)
        if recalled:
            stamp = time.monotonic()
            record, assembled, _, _ = manifest.read(path, resume[name], require_retained=True, **base)
            materialization_seconds = time.monotonic() - stamp
            result = closure.Result(assembled, record, resume[name])
        else:
            result = closure.update(root, closure.Request(capsule, source(root), base=parent, retained=True,
                                                          logs=case / 'producer'),
                                    lib, apps, targets=targets, providers=PROVIDERS, isolated_fixture=True)
            record = result.record
            stamp = time.monotonic()
            _, assembled, _, _ = manifest.read(path, result.seal, require_retained=True, **base)
            materialization_seconds = time.monotonic() - stamp
        require(assembled == result.export, name + ': detached semantics differ')
        status = record['metrics']['selection']
        if parent is not None:
            require({key for key, row in status['audit'].items() if row['status'] in ('added', 'changed')} == set(audit),
                    name + ': wrong audit selection: ' + str(status['audit']))
            require({key for key, row in status['build'].items() if row['status'] in ('added', 'changed')} == set(build),
                    name + ': wrong link selection: ' + str(status['build']))
            require(set(record['tombstones']['audit']) | set(record['tombstones']['build']) == set(removed),
                    name + ': incorrect root tombstone')
        measurements = {'materialization_seconds': round(materialization_seconds, 6)}
        if name != 'base':
            archive = case / 'closure.tar.xz'
            if not recalled:
                stamp = time.monotonic()
                manifest.pack(path, result.seal, archive, **base)
                measurements['compression_seconds'] = round(time.monotonic() - stamp, 6)
            measurements['compressed_bytes'] = archive.stat().st_size
        executions = {}
        if expected is not None:
            if recalled:
                for target, value in zip(targets, expected, strict=True):
                    binary = f'workspace/lean/.lake/build/bin/{target}'
                    raw = case / 'runtime'
                    stdout, stderr = (raw / (target + '.stdout.log')).read_text(), (raw / (target + '.stderr.log')).read_text()
                    require(stdout == f'{value}\n' and stderr == '', 'wrong retained runtime transcript')
                    executions[target] = {'binary': record['build'][target]['products'][binary],
                                          'argv': [str(root / binary.removeprefix('workspace/'))],
                                          'exit': 0, 'stdout': stdout, 'stderr': stderr, 'expected': value}
            else:
                executions = observe(root, targets, expected, case / 'runtime')
            for target, row in executions.items():
                qualification.consume(target, row['stdout'].encode('utf-8'))
        compact = case / 'compact'
        if recalled:
            compact_path = compact / manifest.MANIFEST
            require(transport.load(compact_path) == {**record, 'base': None}, 'wrong resumed compact manifest')
            compact_id = transport.digest(compact_path)
        else:
            stamp = time.monotonic()
            compact_id = manifest.compact(path, result.seal, compact, require_retained=True, **base)
            measurements['compact_seconds'] = round(time.monotonic() - stamp, 6)
        cases[name] = {'closure': result.seal, 'compact': compact_id, 'qualifies': qualification.key(record['build']),
                       'executions': executions, 'measurements': measurements}
        print(name, result.seal, f"{record['metrics']['wall_seconds']}s", flush=True)
        return result, (compact / manifest.MANIFEST, compact_id)

    baseline, base = phase('base', expected=[13, 9, 7])
    warm, _ = phase('warm', parent=base)
    require(warm.export == baseline.export and cases['warm']['qualifies'] == cases['base']['qualifies'] and
            [x['kind'] for x in warm.record['metrics']['launches']] == ['locate-toolchain', 'compiler'],
            'warm run failed to reuse exactly the effective inventory and observations')
    (root / 'README').write_text(FILES['README'] + '<!-- unrelated project comment -->\n')
    readme, base = phase('unrelated-comment', parent=base)
    require(readme.export == baseline.export and readme.record['source'] != baseline.record['source'],
            'source identity was copied or an unrelated comment changed semantic coverage')
    (root / 'lean/Zcash/Leaf.lean').write_text(FILES['lean/Zcash/Leaf.lean'].replace(':= 4', ':= 6'))
    leaf, base = phase('private-leaf', parent=base, expected=[15, 9, 7],
                       audit=['library', 'worker:Zcash.First'], build=['first'])
    require(leaf.export != baseline.export and
            cases['private-leaf']['executions']['second']['binary'] == cases['base']['executions']['second']['binary'],
            'private edit missed its reverse-dependent root or rebuilt an unrelated executable')
    (root / 'lean/Zcash/Shared.lean').write_text(FILES['lean/Zcash/Shared.lean'].replace(':= 9', ':= 19'))
    shared, base = phase(evidence._RUNTIME_PRODUCER, parent=base, expected=[25, 19, 7],
                         audit=['library', 'worker:Zcash.First', 'worker:Zcash.Second'], build=['first', 'second'])
    (root / 'lean/Zcash/Proof.lean').write_text(
        'module\nimport Zcash.Leaf\nprivate theorem privateEq (n : Nat) : n = n := Eq.trans rfl rfl\n'
        'public theorem carried (n : Nat) (_premise : True) : n = n := privateEq n\n')
    proof, base = phase('proof-and-premise', parent=base, audit=['library'])
    proved = next(row for row in proof.export['declarations'] if row['name_text'] == 'carried')
    original = next(row for row in shared.export['declarations'] if row['name_text'] == 'carried')
    require(proved['premises'] != original['premises'] and proved['proof_dependencies'] != original['proof_dependencies']
            and proof.record['build'] == shared.record['build'], 'audit did not retain the changed proof-only closure')
    fixture_case = evidence._RECONSUMED
    reader, base = phase(fixture_case, parent=base)
    evidence._check_reused_workers(reader.record, proof.record, shared.record)
    inputs = directory / fixture_case / 'qualification'
    qualification = evidence._Qualification(fixture_case, inputs)
    require(reader.export == proof.export and
            cases[fixture_case]['qualifies'] != cases['proof-and-premise']['qualifies'] and
            qualification.key(reader.record['build'], families=[*targets, 'right-context']) !=
            cases[fixture_case]['qualifies'],
            'qualification retained a stale reader, expected source or case family')
    producer = evidence._RUNTIME_PRODUCER
    original_runtime = directory / producer / 'runtime'
    original_executions = cases[producer]['executions']
    cases[fixture_case]['reconsumption'] = qualification.replay(original_runtime, original_executions,
                                                               reader.record['build'])
    comparator = directory / evidence._CONTROL_READER
    comparator.parent.mkdir(parents=True, exist_ok=True)
    if not comparator.exists():
        with comparator.open('xb') as stream:
            stream.write(evidence._REJECTING_READER)
    comparator_failure = evidence._comparator_rejection(inputs, comparator, qualification, original_runtime,
                                                        original_executions, reader.record['build'])
    (root / 'lean/provider.c').write_text(FILES['lean/provider.c'].replace('return 7', 'return 11'))
    native, base = phase('linked-native-input', parent=base, expected=[25, 19, 11], build=['native'])
    require(native.export == reader.export and native.record['build']['native']['products'][
            'workspace/lean/.lake/build/bin/native'] != reader.record['build']['native']['products'][
            'workspace/lean/.lake/build/bin/native'], 'native provider input did not relink the actual consumer')
    leaf_file = root / 'lean/Zcash/Leaf.lean'
    leaf_file.write_text(leaf_file.read_text().replace('public def leaf',
                         'private def nativeLeaf : Nat := 8\n@[implemented_by nativeLeaf] public def leaf'))
    substitution, base = phase('compiler-substitution', parent=base, expected=[27, 19, 11],
                               audit=['library', 'worker:Zcash.First'], build=['first'])
    require(any(row['declaration'] == 'leaf' and row['violation']['code'] == 'implemented_by'
                for row in substitution.export['integrity_violations']),
            'runtime substitution did not reach the ordinary integrity inventory')
    config = root / 'lean/lakefile.toml'
    config.write_text(config.read_text().replace('name = "closureFixture"',
                      'name = "closureFixture"\nmoreLeanArgs = ["-DmaxRecDepth=1200"]', 1))
    flags, base = phase('compiler-flags', parent=base,
                        audit=['library', 'extra:Zcash.Meta.CompilerLowering', *('worker:' + name for name in apps)],
                        build=targets)
    require(flags.record['context']['build']['configuration'] != substitution.record['context']['build']['configuration'],
            'compiler flag control was not bound to the build')
    (root / 'lean/Zcash/Proof.lean').unlink()
    for name in ('CopyA', 'CopyB'):
        (root / f'lean/Zcash/{name}.lean').write_text('module\n')
    lib = list(evidence._FINAL_LIBRARY)
    apps, targets = list(evidence._FINAL_WORKERS.values()), list(evidence._FINAL_WORKERS)
    expected_final = evidence.PHASES[evidence._FINAL][3]
    final, base = phase(evidence._FINAL, parent=base, expected=[expected_final[target] for target in targets],
                        audit=['library'], removed=['worker:Zcash.Second', 'second'])
    require('carried' not in {row['name_text'] for row in final.export['declarations']} and
            {row['module'] for row in final.export['modules']} >= {'Zcash.CopyA', 'Zcash.CopyB'} and
            final.record['audit']['library']['files']['workspace/lean/Zcash/CopyA.lean'] ==
            final.record['audit']['library']['files']['workspace/lean/Zcash/CopyB.lean'],
            'equal content merged distinct modules or a removed proof survived')
    clean = directory / 'clean'
    for path in root.rglob('*'):
        if path.is_file() and '.lake' not in path.relative_to(root).parts:
            destination = clean / path.relative_to(root)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, destination)
    clean_logs = directory / 'clean-original'
    clean_logs.mkdir()
    producer = closure.Producer(clean, closure.Request(directory / 'unused', source(clean), logs=clean_logs),
                                'lake', True)
    obj = clean / PROVIDERS['native'].output
    obj.parent.mkdir(parents=True)
    producer.launch('provider', [producer.clang, '-O2', '-nostdinc', '-c', str(clean / 'lean/provider.c'),
                    '-o', str(obj)], clean / 'lean')
    producer.launch('lake-build', [producer.lake, *closure.BUILD_FLAGS, 'build',
                                   *('+' + name for name in [*lib, closure.AUDITOR]), *targets], clean / 'lean')
    options = dict(lake=producer.lake, env=producer.env, isolated_fixture=True,
                   capture=lambda args, cwd: producer.launch('full-export', args, cwd))
    full = integrity.export_selected_environment(clean, lib, apps, **options)
    require(full == final.export and source(clean) == final.record['source'],
            'independent clean export and current incremental environment differ')
    executions = observe(clean, targets, [expected_final[target] for target in targets], directory / 'clean-runtime')
    cases[evidence._CLEAN] = {'effective': integrity.digest(full), 'source': source(clean),
                             'executions': executions, 'launches': producer.metrics['launches']}
    controls(directory, root, base, lib, apps, targets, cases)
    cases['controls'][evidence._COMPARATOR_CONTROL] = comparator_failure
    write(directory / 'cases.json', cases)
    return cases


def controls(directory, root, base, lib, apps, targets, cases):
    result = {}
    controls_dir = directory / 'controls'
    controls_dir.mkdir(exist_ok=True)

    def reject(name, expected, action):
        try:
            action()
        except (ValueError, OSError) as exc:
            require(expected in str(exc), f'{name} failed for wrong reason: {exc}')
            result[name] = str(exc)
            print(name, 'rejected', flush=True)
        else:
            raise AssertionError(name + ' was not rejected')

    record = manifest.read_manifest(*base)
    reject('wrong-base-seal', 'wrong closure manifest seal', lambda: manifest.read(base[0], '1' * 64))
    warm_path = directory / 'warm/closure/closure.json'
    reject('missing-base', 'missing, wrong or cyclic closure base',
           lambda: manifest.read(warm_path, cases['warm']['closure']))
    reject('wrong-base', 'missing, wrong or cyclic closure base',
           lambda: manifest.read(warm_path, cases['warm']['closure'], base=base[0], base_seal=base[1]))
    for suffix in ('.olean.private', '.ir'):
        path = root / ('lean/.lake/build/lib/lean/Zcash/Leaf' + suffix)
        original = path.read_bytes()
        path.unlink()
        def missing():
            closure.update(root, closure.Request(controls_dir / ('missing' + suffix), source(root), base=base),
                           lib, apps, targets=targets, providers=PROVIDERS, isolated_fixture=True)
        reject('missing' + suffix, 'missing or indirect dependency', missing)
        path.write_bytes(original)
    path = root / 'lean/.lake/build/lib/lean/Zcash/Leaf.olean.private'
    data = path.read_bytes()
    path.write_bytes(bytes([data[0] ^ 1]) + data[1:])
    reject('same-size-artifact-substitution', 'unchanged source has wrong artifact',
           lambda: closure.update(root, closure.Request(controls_dir / 'corrupt', source(root), base=base),
                                  lib, apps, targets=targets, providers=PROVIDERS, isolated_fixture=True))
    path.unlink()
    foreign = controls_dir / 'same-content.private'
    foreign.write_bytes(data)
    path.symlink_to(foreign)
    reject('foreign-symlink', 'missing or indirect dependency',
           lambda: closure.update(root, closure.Request(controls_dir / 'foreign', source(root), base=base),
                                  lib, apps, targets=targets, providers=PROVIDERS, isolated_fixture=True))
    path.unlink()
    path.write_bytes(data)

    # Re-seal the producer manifest after removing a private occurrence. The
    # ordinary semantic closure reader must reject it even with the new seal.
    bad = controls_dir / 'missing-retained.json'
    record['retained'] = [name for name in record['retained'] if name !=
                          'workspace/lean/.lake/build/lib/lean/Zcash/Leaf.olean.private']
    write(bad, record)
    reject('rehashed-missing-private', 'standalone audit is missing private/interpreter inputs',
           lambda: manifest.effective(record, manifest.Objects(base[0].parent), require_retained=True))
    record = manifest.read_manifest(*base)
    record['selection']['applications'].append('Zcash.Unselected')
    bad = controls_dir / 'stale-rehashed.json'
    write(bad, record)
    reject('rehashed-incorrect-root', 'incomplete or stale root inventory',
           lambda: manifest.effective(record, manifest.Objects(base[0].parent), require_retained=True))
    cases['controls'] = result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--resume', type=Path, help='independently selected seals of completed v2 producer phases')
    args = parser.parse_args()
    run(args.output.absolute(), None if args.resume is None else transport.load(args.resume.absolute()))
