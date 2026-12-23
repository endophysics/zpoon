"""Isolated mutation controls for Sapling's shared ordered-frontier mechanics.

The bounded-depth witness uses the actual generic Lean executable and an
independent complete interval tree. It is not a Pedersen or block-acceptance
observation. No compilation failure is counted as a behavioral distinction.
"""
from __future__ import annotations

import difflib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from historical_mutation import Edit, apply_edit, isolated_lean
from sapling_tree_reference import PerfectTree, compression_message, decode_frontier, toy_compression
from note_tree_semantic_mutations import prepare_overlay
from lean_artifacts import dependency_selected, module_files, search_path
from mutation_module_closure import _members
from lean_header import read_header
from v5_wire_mutations import compilation_order, mutation_closure
from observations import identity
from qualification import require, run_process as _run_process

EXEC = 'Zcash/Pools/Orchard/NoteTree/Exec.lean'
WITNESS = 'Tests/SaplingTreeComponent.lean'
SPEC = 'Zcash/Pools/Sapling/NoteTree/Spec.lean'
COMPRESSION = 'Zcash/Pools/Sapling/NoteTree/Compression.lean'
PARAMETER_WITNESS = 'Tests/SaplingTreeMutationWitness.lean'
PARAMETERS = {
    'off-by-one-level': (
        Edit(SPEC, 'def sourceMessage ', 'leBits 6 (depth - 1 - h.val)',
             'leBits 6 (depth - h.val)'),),
    'wrong-uncommitted': (
        Edit(SPEC, 'def uncommitted : Node', '⟨1, by decide⟩', '⟨2, by decide⟩'),),
    # Alter both the source relation and its transport while the independent
    # bit-string expectation and unchanged consumer remain fixed.
    'coupled-per-field-alignment': (
        Edit(SPEC, 'def sourceMessage ',
             'leBits 6 (depth - 1 - h.val) ++ leBits 255 left.val ++ leBits 255 right.val',
             'leBits 8 (depth - 1 - h.val) ++ leBits 256 left.val ++ leBits 256 right.val'),
        Edit(COMPRESSION, 'def packedBits ',
             'BitVec 516 :=\n  (childBits right ++ childBits left) ++ levelBits level',
             'BitVec 520 :=\n  (BitVec.ofNat 256 right.val ++ BitVec.ofNat 256 left.val) ++ BitVec.ofNat 8 level.val')),
}
# Sapling instantiates precisely these generic append mechanics. The small
# witness is a supplied model, not an execution of 2**32 Sapling appends.
CASES = {
    'full-tree-off-by-one': (
        Edit(EXEC, 'def appendMany (',
             'if count + leaves.length ≤ capacity d then',
             'if count + leaves.length < capacity d then'),
        {'depth': 2, 'batches': [[0, 2, 0, 2]]},
        {'error': 'model capacity', 'trace': []}),
}
OCCURRENCES = 'Zcash/Validation/Historical/SaplingTreeOccurrences.lean'
SOURCE_HASH = '381d8cec848fd5eae2fdc2584e14f81eb9751a5b4d3173147d888a6cf255ba96'
SOURCE_ROWS = (
    (2101, 2133, 'c8a7fa934237583288a87b715bf2ae09f4cba5b78aedc3dd689502b8e0e7a536'),
    (3049, 3081, '19aecef780601d2cc8dcfa5e6976251d575268294cecf877b4652d24472db471'),
)
SOURCE_MUTATIONS = {
    'skipped-original-commitment': '(fromViews 0 parentCount view.transactions).drop 1',
    'reversed-original-commitments': '(fromViews 0 parentCount view.transactions).reverse',
    'duplicated-original-commitment':
        '(fromViews 0 parentCount view.transactions) ++ (fromViews 0 parentCount view.transactions).take 1',
}
PARENT = 'Zcash/Validation/Historical/SaplingTreeValidation.lean'
MIXED = 'Zcash/Validation/Historical/MixedBlockValidationExec.lean'
CONTROL_CASES = {
    'wrong-parent-count': (
        Edit(PARENT, 'def checkParent ', 'if frontier.count ≠ parent.current.leafCount then',
             'if false then'),
        'Tests/SaplingTreeParentMutationWitness.lean',
        {'valid': 'ok', 'wrongCount': 'parentCount'}, {'valid': 'ok', 'wrongCount': 'ok'}),
    'root-only-comparison': (
        Edit(MIXED, 'def compareSapling ', 'if computed = native.sapling then',
             'if computed.root = native.sapling.root then'),
        'Tests/SaplingTreeComparisonMutationWitness.lean',
        {'equal': {'count': 0, 'frontier': [0, 0, 0]}, 'frontier': 'comparison', 'count': 'comparison'},
        {'equal': {'count': 0, 'frontier': [0, 0, 0]},
         'frontier': {'count': 1, 'frontier': [1] + [0] * 34},
         'count': {'count': 1, 'frontier': [0, 0, 0]}}),
    # With full equality, installing native rather than computed is
    # observationally identical. Pair it with the weakened comparator.
    'root-only-native-installation': (
        Edit(MIXED, 'def compareSapling ',
             'if computed = native.sapling then .ok { native with sapling := computed }',
             'if computed.root = native.sapling.root then .ok { native with sapling := native.sapling }'),
        'Tests/SaplingTreeComparisonMutationWitness.lean',
        {'equal': {'count': 0, 'frontier': [0, 0, 0]}, 'frontier': 'comparison', 'count': 'comparison'},
        {'equal': {'count': 0, 'frontier': [0, 0, 0]},
         'frontier': {'count': 0, 'frontier': [0, 0, 0]},
         'count': {'count': 0, 'frontier': [0, 0, 0]}}),
}
GUARD = 'Tests/SaplingTreeFinisherMutationGuard.lean'
OMISSIONS = {
    'omitted-pure-checker': Edit(
        MIXED, 'def finish ',
        'let computed ← (Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)\n'
        '    (SaplingTreeValidation.plan scope.prepared scope.commitments.projection)).mapError .saplingTree',
        'let computed := scope.prepared.before.sapling.current'),
    'omitted-staged-checker': Edit(
        MIXED, 'def finishM ',
        'let tree ← ExceptT.mk ((·.mapError Error.saplingTreeTransport) <$>\n'
        '      SaplingTreeStaged.run saplingExchange (saplingContext noteJob scope)\n'
        '        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection))\n'
        '    let computed ← ExceptT.mk (pure (tree.mapError Error.saplingTree))',
        'let computed := scope.prepared.before.sapling.current'),
}
PRINCIPAL = 'Zcash/Chain/Historical/SaplingTreeProofs.lean'
PRINCIPAL_GUARD = 'Tests/SaplingTreeDependencies.lean'
OPAQUE_ID = 'opaque-append-premise'
OPAQUE_EDIT = Edit(
    PRINCIPAL, 'theorem validateExact_saplingTree ',
    'theorem validateExact_saplingTree {sha : Sha256.Interpretation}',
    'theorem validateExact_saplingTree {sha : Sha256.Interpretation}\n'
    '    (_opaque : ∀ (primitives : Zcash.Primitives.Historical.HistoricalPrimitives)\n'
    '      (context : Zcash.Primitives.Historical.NativeBlockContext) (frontier : ByteArray),\n'
    '      primitives.saplingAppend context frontier = none)')
CODEC_SPEC = 'Zcash/Pools/Sapling/NoteTree/CodecSpec.lean'
CODEC_GUARD = 'Tests/SaplingTreeCodecMutationGuard.lean'
WEAKEN_ID = 'codec-source-invalid-option'
WEAKEN_EDIT = Edit(
    CODEC_SPEC, 'inductive OptionBytes ',
    'OptionBytes (some node) cursor next',
    'OptionBytes (some node) cursor next\n'
    '  | absentAny (tag : Nat) : LESpec 1 cursor tag next → OptionBytes none cursor next')
IDS = (*CASES, *PARAMETERS, *CONTROL_CASES, *SOURCE_MUTATIONS, *OMISSIONS, OPAQUE_ID, WEAKEN_ID)


def _expected(query):
    depth = query['depth']
    leaves = []
    rows = []
    for batch in query['batches']:
        leaves.extend(batch)
        obs = PerfectTree(leaves, toy_compression, depth=depth).observe()
        count, intervals = decode_frontier(bytes.fromhex(obs.frontier), depth)
        last = intervals.pop((count - 1, 1)) if count else None
        rows.append({'count': count, 'position': obs.position, 'root': obs.root, 'leaf': last,
                     'siblings': [[start, width, intervals[start, width]]
                                  for start, width in sorted(intervals, key=lambda span: span[1])]})
    return {'result': rows, 'trace': []}


def _parameter_expectation(name=None):
    if name == 'coupled-per-field-alignment':
        width, value = 520, 1 | (2 << 8) | (3 << 264)
        packed = list(value.to_bytes(65, 'little'))
    else:
        width = 516
        value = (2 if name == 'off-by-one-level' else 1) | (2 << 6) | (3 << 261)
        packed = list(compression_message(1, 2, 3))
    return {'source': [(value >> i) & 1 for i in range(width)], 'packed': packed,
            'uncommitted': 2 if name == 'wrong-uncommitted' else 1}


def _source_expectation(raw):
    require(hashlib.sha256(raw).hexdigest() == SOURCE_HASH, 'wrong original V4 block')
    rows = []
    for index, (start, stop, wire) in enumerate(SOURCE_ROWS):
        require(raw[start:stop].hex() == wire, 'original commitment span changed')
        rows.append({'tx': 1, 'format': 4, 'output': index, 'position': 7 + index,
                     'span': [start, stop], 'wire': wire, 'value': bytes.fromhex(wire)[::-1].hex()})
    return {'result': rows, 'trace': []}


def _source_mutant(name, expected):
    rows = expected['result']
    if name == 'skipped-original-commitment':
        changed = rows[1:]
    elif name == 'reversed-original-commitments':
        changed = list(reversed(rows))
    else:
        changed = rows + rows[:1]
    return {'result': changed, 'trace': []}


def _file(base, path):
    record = identity(path)
    del record['path']
    record['relative'] = Path(path).relative_to(base).as_posix()
    return record


def _read(base, record):
    rel = Path(record['relative'])
    require(not rel.is_absolute() and '..' not in rel.parts, 'unsafe mutation artifact path')
    path = base / rel
    require(path.resolve().is_relative_to(base.resolve()), 'mutation artifact escapes evidence directory')
    current = identity(path)
    require(current['sha256'] == record['sha256'] and current['bytes'] == record['bytes'],
            f'mutation artifact changed: {rel}')
    return path


def _check_patch(base, record, edits, originals):
    paths = list(dict.fromkeys(edit.path for edit in edits))
    require(list(originals) == paths, 'patch source inventory changed')
    parts = []
    for path in paths:
        before = originals[path]
        after = before
        for edit in edits:
            if edit.path == path:
                after = apply_edit(after, edit)
        parts.extend(difflib.unified_diff(before.splitlines(keepends=True),
                                         after.splitlines(keepends=True),
                                         f'a/lean/{path}', f'b/lean/{path}'))
    require(_read(base, record).read_text() == ''.join(parts), 'retained patch differs from declared edits')


def _label(path):
    return 'compile-' + Path(path).with_suffix('').as_posix().replace('/', '-')


def _group(source, module, destination, base):
    """Retain the complete consumed module group, without linking mutable outputs."""
    suffixes = module_files(module)
    required = suffixes if read_header(source.read_text()).is_module else {'.olean': module}
    records = {}
    for suffix, path in required.items():
        require(path.is_file() and not path.is_symlink(), f'missing or symlinked module artifact: {path}')
        target = Path(str(destination) + suffix)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        records[suffix] = _file(base, target)
    return records


def _plan(root, name):
    paths, witness = _case_paths(name)
    changed = {Path(path) for path in paths}
    consumer = Path(witness)
    affected = mutation_closure(root / 'lean', changed, changed | {consumer})
    return [p.as_posix() for p in compilation_order(root / 'lean', affected - {consumer})], witness


def _compile(sandbox, overlay, out, path, lean, launches, env, run_process):
    compiled = overlay / Path(path).with_suffix('.olean')
    compiled.parent.mkdir(parents=True, exist_ok=True)
    run_process(sandbox, out, _label(path),
                [str(lean), f'--root={sandbox}', '-o', str(compiled), str(sandbox / path)],
                launches, timeout=60, env=env)
    retained = out / 'rebuilt' / Path(path).with_suffix('')
    group = _group(sandbox / path, compiled, retained, out.parent)
    launches[-1]['launch']['produced'] = group
    return out.parent / group['.olean']['relative']


def _build(root, sandbox, out, edit, lean, launches, run_process):
    paths, witness = _plan(root, out.name)
    overlay, env = prepare_overlay(root, sandbox, *paths, witness)
    retained = None
    for path in paths:
        result = _compile(sandbox, overlay, out, path, lean, launches, env, run_process)
        if path == edit.path:
            retained = result
    require(retained is not None, f'{out.name}: edited module omitted from closure')
    return env, identity(retained)


def _case_paths(name):
    if name in PARAMETERS:
        return [SPEC, COMPRESSION], PARAMETER_WITNESS
    if name in CASES:
        return [CASES[name][0].path], WITNESS
    if name in CONTROL_CASES:
        return [CONTROL_CASES[name][0].path], CONTROL_CASES[name][1]
    if name in SOURCE_MUTATIONS:
        return [OCCURRENCES], WITNESS
    if name in OMISSIONS:
        return [OMISSIONS[name].path], GUARD
    if name == OPAQUE_ID:
        return [PRINCIPAL], PRINCIPAL_GUARD
    return [CODEC_SPEC], CODEC_GUARD


def _classification(name):
    if name in OMISSIONS or name in (OPAQUE_ID, WEAKEN_ID):
        return 'integrity'
    if name in ('coupled-per-field-alignment', 'root-only-native-installation'):
        return 'combined'
    return 'behavioral'


def _capture_command(base, command):
    return {'label': command['label'], 'exitCode': command['exitCode'],
            'timedOut': command['timedOut'], 'launch': command['launch'],
            'stdout': _file(base, Path(command['stdout']['path'])),
            'stderr': _file(base, Path(command['stderr']['path']))}


def _check_launches(output, row, compiler, root, dependency=False):
    """Check launch-time observations against the prescribed sequence and retained bytes."""
    name = row['id']
    paths, witness = _plan(root, name)
    changed_paths, _ = _case_paths(name)
    commands = row['commands']
    classification = _classification(name)
    require(row.get('classification') == classification, f'{name}: wrong mutation classification')
    guard = classification == 'integrity'
    labels = (['original-guard'] if guard else ['original']) + [
        _label(path) for path in paths] + (['mutant-guard'] if guard else ['execute'])
    require([c.get('label') for c in commands] == labels, f'{name}: wrong command sequence')
    modules = [command.get('launch', {}).get('produced') for command in commands[1:1 + len(paths)]]
    require(all(isinstance(group, dict) for group in modules), f'{name}: missing compiled module')
    executable = {k: compiler[k] for k in ('bytes', 'sha256')}
    for index, command in enumerate(commands):
        launch = command.get('launch')
        require(isinstance(launch, dict), f'{name}: missing launch observation')
        baseline = index == 0
        compile_index = index - 1
        compiling = 0 <= compile_index < len(paths)
        label = command['label']
        for stream in ('stdout', 'stderr'):
            require(command[stream]['relative'] == f'{name}/{label}.{stream}.log',
                    f'{name}: foreign command transcript')
        if compiling:
            produced = launch.get('produced')
            suffixes = module_files(Path('x.olean')) if read_header(
                (root / 'lean' / paths[compile_index]).read_text()).is_module else {'.olean': None}
            require(isinstance(produced, dict) and set(produced) == set(suffixes),
                    f'{name}: wrong compiled module roles')
            for suffix, record in produced.items():
                require(record['relative'] == f"{name}/rebuilt/{Path(paths[compile_index]).with_suffix('').as_posix()}{suffix}",
                        f'{name}: wrong compiled module')
                _read(output, record)
        cwd = 'source/lean' if baseline else 'sandbox/lean'
        target = paths[compile_index] if compiling else witness
        argv = (['compiler', '--root=sandbox/lean', '-o',
                 'overlay/' + str(Path(target).with_suffix('.olean')), 'sandbox/lean/' + target]
                if compiling else
                ['compiler'] + ([] if guard else ['--run']) + [cwd + '/' + target])
        require(launch.get('argv') == argv and launch.get('cwd') == cwd,
                f'{name}: wrong argv or logical cwd')
        require(launch.get('executable') == executable, f'{name}: wrong executable identity')
        require(launch.get('leanPath') == (['original-build'] if baseline else ['overlay']) +
                (['ethlib-build'] if dependency else []),
                f'{name}: wrong LEAN_PATH order')
        expected_input = row.get('input') if not compiling else None
        require('stdin' in launch and launch['stdin'] == expected_input, f'{name}: wrong stdin identity')
        observed_source = launch.get('source')
        require(isinstance(observed_source, dict) and observed_source.get('relative') == f'{name}/{label}.source.lean',
                f'{name}: wrong command source role')
        actual_source = _read(output, observed_source).read_bytes()
        if compiling:
            if name in PARAMETERS:
                item = next((item for item in row['sources'] if item['path'] == target), None)
                expected_source = (_read(output, item['mutant']).read_bytes() if item
                                   else (root / 'lean' / target).read_bytes())
            elif target in changed_paths:
                expected_source = _read(output, row['mutant']).read_bytes()
            else:
                expected_source = (root / 'lean' / target).read_bytes()
        else:
            expected_source = _read(output, row['guard' if guard else 'witness']).read_bytes()
        require(actual_source == expected_source, f'{name}: wrong command source')
        selected_paths = paths if baseline or not compiling else paths[:compile_index]
        selected = launch.get('selected')
        require(isinstance(selected, list) and len(selected) == len(selected_paths),
                f'{name}: missing selected modules')
        for module_index, (entry, path) in enumerate(zip(selected, selected_paths)):
            require(isinstance(entry, dict) and entry.get('module') == str(Path(path).with_suffix('.olean'))
                    and entry.get('role') == ('original-build' if baseline else 'overlay'),
                    f'{name}: wrong selected module or role')
            group = entry.get('artifacts')
            suffixes = module_files(Path('x.olean')) if read_header((root / 'lean' / path).read_text()).is_module else {'.olean': None}
            require(isinstance(group, dict) and set(group) == set(suffixes),
                    f'{name}: wrong selected module identity')
            for suffix, record in group.items():
                require(record.get('relative') == f"{name}/selected/{label}/{Path(path).with_suffix('').as_posix()}{suffix}",
                        f'{name}: wrong selected module identity')
                _read(output, record)
                if not baseline:
                    produced = modules[module_index][suffix]
                    require((record['sha256'], record['bytes']) == (produced['sha256'], produced['bytes']),
                            f'{name}: selected changed module differs from retained output')
        if not baseline and not compiling:
            for path, record in zip(changed_paths, row['modules'] if name in PARAMETERS else [row['module']]):
                index = paths.index(path)
                require(record == modules[index]['.olean'], f'{name}: wrong edited module role')
                if name not in PARAMETERS or any(edit.path == path for edit in PARAMETERS[name]):
                    baseline_group = commands[0]['launch']['selected'][index]['artifacts']
                    require(any((baseline_group[s]['sha256'], baseline_group[s]['bytes']) !=
                                (modules[index][s]['sha256'], modules[index][s]['bytes'])
                                for s in modules[index]), f'{name}: stale original module group')


def run(root: Path, output: Path, *, original_block: Path, lake: str | None = None):
    root, output = Path(root).resolve(), Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    require(not any(output.iterdir()), 'mutation evidence directory must be empty')
    lake = lake or os.environ.get('ZPOON_LAKE', 'lake')
    prefix = subprocess.run([lake, 'env', 'lean', '--print-prefix'], cwd=root / 'lean',
                            text=True, capture_output=True, timeout=15, check=True).stdout.strip()
    lean = Path(prefix) / 'bin/lean'
    compiler = identity(lean, executable=True)
    dependency = dependency_selected(root / 'lean')
    dependency_roles = {}
    dependency_library = None
    if dependency:
        from ethlib_dependency import modules, verified_library
        dependency_library = verified_library(root / 'lean')
        for name in sorted(modules(root / 'lean')):
            for relative in module_files(Path(name.replace('.', '/') + '.olean')).values():
                target = output / 'dependency' / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(dependency_library / relative, target)
                dependency_roles[relative.as_posix()] = _file(output, target)
    env = {**os.environ, 'LEAN_PATH': search_path(root / 'lean', root / 'lean/.lake/build/lib/lean')}

    def run_process(cwd, case, label, argv, launches, *, env, stdin=None, **kwargs):
        # Observe the actual arguments, environment and selected files immediately
        # before the process starts, while the temporary overlay still exists.
        paths, _ = _plan(root, case.name)
        baseline = cwd == root / 'lean'
        overlay = cwd / '.lake/build/lib/lean'
        roots = [(str(lean), 'compiler'),
                 (str(root / 'lean/.lake/build/lib/lean'), 'original-build'),
                 (str(root / 'lean'), 'source/lean')]
        if dependency_library is not None:
            roots.append((str(dependency_library), 'ethlib-build'))
        if not baseline:
            roots.extend([(str(overlay), 'overlay'), (str(cwd), 'sandbox/lean')])
        roots.sort(key=lambda pair: len(pair[0]), reverse=True)

        def logical(value):
            for physical, role in roots:
                if value == physical or value.startswith(physical + '/'):
                    return role + value[len(physical):]
                if value.startswith('--root=' + physical):
                    return '--root=' + role + value[len('--root=' + physical):]
            return value

        command = [logical(arg) for arg in argv]
        search = [logical(p) for p in env['LEAN_PATH'].split(os.pathsep)]
        compiling = label.startswith('compile-')
        available = paths if baseline or not compiling else paths[ : [_label(p) for p in paths].index(label)]
        selected = []
        for path in available:
            module = Path(path).with_suffix('.olean')
            chosen = next((Path(p) / module for p in env['LEAN_PATH'].split(os.pathsep)
                           if (Path(p) / module).is_file()), None)
            require(chosen is not None, f'{case.name}: selected module missing: {module}')
            # Baseline inputs may be immutable links; copy the resolved bytes.
            snapshot = case / 'selected' / label / module.with_suffix('')
            source = (root / 'lean' if baseline else cwd) / path
            suffixes = module_files(chosen)
            required = suffixes if read_header(source.read_text()).is_module else {'.olean': chosen}
            artifacts = {}
            for suffix, artifact in required.items():
                require(artifact.is_file() and (baseline or not artifact.is_symlink()),
                        f'{case.name}: missing or stale selected artifact: {artifact}')
                dest = Path(str(snapshot) + suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(artifact, dest)
                artifacts[suffix] = _file(output, dest)
            selected.append({'module': module.as_posix(), 'role': search[0], 'artifacts': artifacts})
        source_path = Path(argv[-1])
        source_snapshot = case / (label + '.source.lean')
        shutil.copyfile(source_path, source_snapshot)
        executable = identity(Path(argv[0]), executable=True)
        observation = {'argv': command, 'cwd': logical(str(cwd)),
                       'executable': {k: executable[k] for k in ('bytes', 'sha256')},
                       'leanPath': search, 'stdin': _file(output, stdin) if stdin else None,
                       'source': _file(output, source_snapshot), 'selected': selected}
        result = _run_process(cwd, case, label, argv, launches, env=env, stdin=stdin, **kwargs)
        launches[-1]['launch'] = observation
        return result

    rows = []
    for name, (edit, query, mutant_expected) in CASES.items():
        case = output / name
        case.mkdir()
        source = (root / 'lean' / edit.path).read_text()
        original = case / 'original.lean'
        original.write_text(source)
        retained = case / 'mutant.lean'
        retained.write_text(apply_edit(source, edit))
        witness = case / 'witness.lean'
        shutil.copyfile(root / 'lean' / WITNESS, witness)
        inputs = case / 'input.jsonl'
        inputs.write_text(json.dumps(query, sort_keys=True) + '\n')
        expected = _expected(query)
        launches = []
        _, baseline, _ = run_process(root / 'lean', case, 'original',
                                     [str(lean), '--run', str(root / 'lean' / WITNESS)],
                                     launches, timeout=30, env=env, stdin=inputs)
        require(json.loads(Path(baseline).read_text()) == expected, f'{name}: independent baseline mismatch')
        binding = {}
        with isolated_lean(root, case, (edit,), binding) as sandbox:
            mutated_env, module = _build(root, sandbox, case, edit, lean, launches, run_process)
            _, actual, _ = run_process(sandbox, case, 'execute',
                                       [str(lean), '--run', str(sandbox / WITNESS)],
                                       launches, timeout=30, env=mutated_env, stdin=inputs)
            actual = json.loads(Path(actual).read_text())
            require(actual == mutant_expected and actual != expected,
                    f'{name}: did not reach intended behavioral distinction')
        rows.append({'id': name, 'input': _file(output, inputs), 'original': _file(output, original),
                     'mutant': _file(output, retained), 'witness': _file(output, witness),
                     'patch': _file(output, case / 'mutation.diff'),
                     'module': _file(output, Path(module['path'])),
                     'expected': expected, 'actual': actual,
                     'commands': [_capture_command(output, c) for c in launches]})
    for name, edits in PARAMETERS.items():
        case = output / name
        case.mkdir()
        source_records = []
        for path in dict.fromkeys(edit.path for edit in edits):
            original = (root / 'lean' / path).read_text()
            mutant = original
            for edit in edits:
                if edit.path == path:
                    mutant = apply_edit(mutant, edit)
            original_path = case / (Path(path).stem + '.original.lean')
            mutant_path = case / (Path(path).stem + '.mutant.lean')
            original_path.write_text(original)
            mutant_path.write_text(mutant)
            source_records.append({'path': path, 'original': _file(output, original_path),
                                   'mutant': _file(output, mutant_path)})
        witness = case / 'witness.lean'
        shutil.copyfile(root / 'lean' / PARAMETER_WITNESS, witness)
        launches = []
        _, baseline, _ = run_process(root / 'lean', case, 'original',
                                     [str(lean), '--run', str(root / 'lean' / PARAMETER_WITNESS)],
                                     launches, timeout=30, env=env)
        expected = _parameter_expectation()
        require(json.loads(Path(baseline).read_text()) == expected, f'{name}: independent parameter baseline mismatch')
        binding = {}
        modules = []
        with isolated_lean(root, case, edits, binding) as sandbox:
            paths, witness_path = _plan(root, name)
            overlay, mutated_env = prepare_overlay(root, sandbox, *paths, witness_path)
            built = {}
            for path in paths:
                built[path] = _compile(sandbox, overlay, case, path, lean, launches, mutated_env, run_process)
            modules.extend(_file(output, built[path]) for path in (SPEC, COMPRESSION))
            _, actual, _ = run_process(sandbox, case, 'execute',
                                       [str(lean), '--run', str(sandbox / PARAMETER_WITNESS)],
                                       launches, timeout=30, env=mutated_env)
            actual = json.loads(Path(actual).read_text())
            require(actual == _parameter_expectation(name) and actual != expected,
                    f'{name}: did not reach prescribed bit-level distinction')
        rows.append({'id': name, 'sources': source_records, 'witness': _file(output, witness),
                     'patch': _file(output, case / 'mutation.diff'), 'modules': modules,
                     'expected': expected, 'actual': actual,
                     'commands': [_capture_command(output, c) for c in launches]})
    for name, (edit, witness_path, expected, wanted) in CONTROL_CASES.items():
        case = output / name
        case.mkdir()
        original = (root / 'lean' / edit.path).read_text()
        original_path, mutant_path = case / 'original.lean', case / 'mutant.lean'
        original_path.write_text(original)
        mutant_path.write_text(apply_edit(original, edit))
        witness = case / 'witness.lean'
        shutil.copyfile(root / 'lean' / witness_path, witness)
        launches = []
        _, baseline, _ = run_process(root / 'lean', case, 'original',
                                     [str(lean), '--run', str(root / 'lean' / witness_path)],
                                     launches, timeout=30, env=env)
        require(json.loads(Path(baseline).read_text()) == expected, f'{name}: baseline mismatch')
        binding = {}
        with isolated_lean(root, case, (edit,), binding) as sandbox:
            mutated_env, module = _build(root, sandbox, case, edit, lean, launches, run_process)
            _, actual, _ = run_process(sandbox, case, 'execute',
                                       [str(lean), '--run', str(sandbox / witness_path)],
                                       launches, timeout=30, env=mutated_env)
            actual = json.loads(Path(actual).read_text())
            require(actual == wanted and actual != expected, f'{name}: wrong behavioral distinction')
        rows.append({'id': name, 'original': _file(output, original_path),
                     'mutant': _file(output, mutant_path), 'witness': _file(output, witness),
                     'patch': _file(output, case / 'mutation.diff'),
                     'module': _file(output, Path(module['path'])), 'expected': expected, 'actual': actual,
                     'commands': [_capture_command(output, c) for c in launches]})
    raw = Path(original_block).read_bytes()
    source_expected = _source_expectation(raw)
    for name, replacement in SOURCE_MUTATIONS.items():
        case = output / name
        case.mkdir()
        edit = Edit(OCCURRENCES, 'def fromBlockView ', 'fromViews 0 parentCount view.transactions', replacement)
        original = (root / 'lean' / edit.path).read_text()
        original_path, mutant_path = case / 'original.lean', case / 'mutant.lean'
        original_path.write_text(original)
        mutant_path.write_text(apply_edit(original, edit))
        witness = case / 'witness.lean'
        shutil.copyfile(root / 'lean' / WITNESS, witness)
        source = case / 'block.raw'
        source.write_bytes(raw)
        query = {'sourceHex': raw.hex(), 'start': 0, 'limit': len(raw), 'parentCount': 7}
        inputs = case / 'input.jsonl'
        inputs.write_text(json.dumps(query, sort_keys=True) + '\n')
        launches = []
        _, baseline, _ = run_process(root / 'lean', case, 'original',
                                     [str(lean), '--run', str(root / 'lean' / WITNESS)],
                                     launches, timeout=30, env=env, stdin=inputs)
        require(json.loads(Path(baseline).read_text()) == source_expected, f'{name}: source baseline mismatch')
        binding = {}
        with isolated_lean(root, case, (edit,), binding) as sandbox:
            mutated_env, module = _build(root, sandbox, case, edit, lean, launches, run_process)
            _, actual, _ = run_process(sandbox, case, 'execute',
                                       [str(lean), '--run', str(sandbox / WITNESS)],
                                       launches, timeout=30, env=mutated_env, stdin=inputs)
            actual = json.loads(Path(actual).read_text())
            require(actual == _source_mutant(name, source_expected), f'{name}: wrong occurrence distinction')
        rows.append({'id': name, 'input': _file(output, inputs), 'block': _file(output, source),
                     'original': _file(output, original_path), 'mutant': _file(output, mutant_path),
                     'witness': _file(output, witness), 'patch': _file(output, case / 'mutation.diff'),
                     'module': _file(output, Path(module['path'])), 'expected': source_expected, 'actual': actual,
                     'commands': [_capture_command(output, c) for c in launches]})
    for name, edit in OMISSIONS.items():
        case = output / name
        case.mkdir()
        original = (root / 'lean' / edit.path).read_text()
        original_path, mutant_path = case / 'original.lean', case / 'mutant.lean'
        original_path.write_text(original)
        mutant_path.write_text(apply_edit(original, edit))
        guard = case / 'guard.lean'
        shutil.copyfile(root / 'lean' / GUARD, guard)
        launches = []
        run_process(root / 'lean', case, 'original-guard', [str(lean), str(root / 'lean' / GUARD)],
                    launches, timeout=30, env=env)
        binding = {}
        with isolated_lean(root, case, (edit,), binding) as sandbox:
            mutated_env, module = _build(root, sandbox, case, edit, lean, launches, run_process)
            diagnostic, _, status = run_process(sandbox, case, 'mutant-guard',
                                                [str(lean), str(sandbox / GUARD)], launches,
                                                timeout=30, env=mutated_env, check=False)
            root_name = 'finishM' if name == 'omitted-staged-checker' else 'finish'
            marker = (f'sapling-finisher Zcash.Validation.Historical.MixedBlockValidation.{root_name} '
                      'omits Zcash.Validation.Historical.SaplingTreeValidation.plan')
            require(status == 1 and marker in diagnostic,
                    f'{name}: elaborated dependency consumer did not diagnose omitted plan')
        rows.append({'id': name, 'original': _file(output, original_path),
                     'mutant': _file(output, mutant_path), 'guard': _file(output, guard),
                     'patch': _file(output, case / 'mutation.diff'),
                     'module': _file(output, Path(module['path'])), 'marker': marker,
                     'commands': [_capture_command(output, c) for c in launches]})
    case = output / OPAQUE_ID
    case.mkdir()
    original = (root / 'lean' / PRINCIPAL).read_text()
    original_path, mutant_path = case / 'original.lean', case / 'mutant.lean'
    original_path.write_text(original)
    mutant_path.write_text(apply_edit(original, OPAQUE_EDIT))
    guard = case / 'guard.lean'
    shutil.copyfile(root / 'lean' / PRINCIPAL_GUARD, guard)
    launches = []
    run_process(root / 'lean', case, 'original-guard', [str(lean), str(root / 'lean' / PRINCIPAL_GUARD)],
                launches, timeout=30, env=env)
    binding = {}
    with isolated_lean(root, case, (OPAQUE_EDIT,), binding) as sandbox:
        mutated_env, module = _build(root, sandbox, case, OPAQUE_EDIT, lean, launches, run_process)
        diagnostic, _, status = run_process(sandbox, case, 'mutant-guard',
                                            [str(lean), str(sandbox / PRINCIPAL_GUARD)], launches,
                                            timeout=30, env=mutated_env, check=False)
        require(status == 1 and 'Sapling consumer regained opaque meaning' in diagnostic and
                'HistoricalPrimitives.saplingAppend' in diagnostic,
                'opaque premise was not detected by the elaborated principal consumer')
    rows.append({'id': OPAQUE_ID, 'original': _file(output, original_path),
                 'mutant': _file(output, mutant_path), 'guard': _file(output, guard),
                 'patch': _file(output, case / 'mutation.diff'),
                 'module': _file(output, Path(module['path'])),
                 'commands': [_capture_command(output, c) for c in launches]})
    case = output / WEAKEN_ID
    case.mkdir()
    original = (root / 'lean' / CODEC_SPEC).read_text()
    original_path, mutant_path = case / 'original.lean', case / 'mutant.lean'
    original_path.write_text(original)
    mutant_path.write_text(apply_edit(original, WEAKEN_EDIT))
    guard = case / 'guard.lean'
    shutil.copyfile(root / 'lean' / CODEC_GUARD, guard)
    launches = []
    run_process(root / 'lean', case, 'original-guard', [str(lean), str(root / 'lean' / CODEC_GUARD)],
                launches, timeout=30, env=env)
    binding = {}
    with isolated_lean(root, case, (WEAKEN_EDIT,), binding) as sandbox:
        mutated_env, module = _build(root, sandbox, case, WEAKEN_EDIT, lean, launches, run_process)
        diagnostic, _, status = run_process(sandbox, case, 'mutant-guard',
                                            [str(lean), str(sandbox / CODEC_GUARD)], launches,
                                            timeout=30, env=mutated_env, check=False)
        require(status == 1 and 'codec option grammar admits an extra tag alternative' in diagnostic,
                'source-only codec weakening was not detected at the option grammar')
    rows.append({'id': WEAKEN_ID, 'original': _file(output, original_path),
                 'mutant': _file(output, mutant_path), 'guard': _file(output, guard),
                 'patch': _file(output, case / 'mutation.diff'),
                 'module': _file(output, Path(module['path'])),
                 'commands': [_capture_command(output, c) for c in launches]})
    for row in rows:
        row['classification'] = _classification(row['id'])
    report = {'schema': 4 if dependency else 3, 'compiler': compiler, 'cases': rows}
    if dependency:
        report['dependencyArtifacts'] = dependency_roles
    (output / 'report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    check_evidence(output, root=root, compiler=compiler)
    return list(IDS)


def _check_dependency_artifacts(output, root, roles):
    from ethlib_dependency import modules
    paths = {path for name in modules(root / 'lean')
             for path in module_files(Path(name.replace('.', '/') + '.olean')).values()}
    require(isinstance(roles, dict) and set(roles) == {p.as_posix() for p in paths},
            'missing dependency artifact roles')
    _members(output / 'dependency', set(paths))
    for path in paths:
        record = roles[path.as_posix()]
        require(record.get('relative') == 'dependency/' + path.as_posix(),
                'foreign dependency artifact role')
        _read(output, record)


def check_evidence(output: Path, *, root: Path | None = None, compiler: dict):
    """Replay evidence against the selected compiler identity, without executing it."""
    output = Path(output)
    root = Path(root) if root is not None else Path(__file__).resolve().parents[1]

    def source(record, relative):
        retained = _read(output, record)
        trusted = root / 'lean' / relative
        require(retained.read_bytes() == trusted.read_bytes(), f'trusted source differs: {relative}')

    from historical_v5_bytes import _strict_load
    report = _strict_load((output / 'report.json').read_text(), 'mutation report')
    dependency = dependency_selected(root / 'lean')
    require(report['schema'] == (4 if dependency else 3) and [r['id'] for r in report['cases']] == list(IDS),
            'mutation inventory changed')
    if dependency:
        _check_dependency_artifacts(output, root, report.get('dependencyArtifacts'))
    require(report['compiler'] == compiler, 'compiler identity changed')
    for row in report['cases']:
        name = row['id']
        _check_launches(output, row, compiler, root, dependency)
        if name == WEAKEN_ID:
            source(row['original'], CODEC_SPEC)
            source(row['guard'], CODEC_GUARD)
            original = _read(output, row['original']).read_text()
            _check_patch(output, row['patch'], (WEAKEN_EDIT,), {CODEC_SPEC: original})
            require(_read(output, row['mutant']).read_text() == apply_edit(original, WEAKEN_EDIT),
                    'codec weakening: wrong edit')
            for key in ('guard', 'patch', 'module'):
                _read(output, row[key])
            commands = row['commands']
            for index, command in enumerate(commands):
                require(command['exitCode'] == (1 if index == len(commands) - 1 else 0) and not command['timedOut'],
                        'codec weakening: unrelated command failure')
                _read(output, command['stdout'])
                _read(output, command['stderr'])
            diagnosis = ''.join(_read(output, commands[-1][key]).read_text() for key in ('stdout', 'stderr'))
            require('codec option grammar admits an extra tag alternative' in diagnosis,
                    'codec weakening: no targeted grammar diagnosis')
            continue
        if name == OPAQUE_ID:
            source(row['original'], PRINCIPAL)
            source(row['guard'], PRINCIPAL_GUARD)
            original = _read(output, row['original']).read_text()
            _check_patch(output, row['patch'], (OPAQUE_EDIT,), {PRINCIPAL: original})
            require(_read(output, row['mutant']).read_text() == apply_edit(original, OPAQUE_EDIT),
                    'opaque premise: wrong edit')
            for key in ('guard', 'patch', 'module'):
                _read(output, row[key])
            commands = row['commands']
            for index, command in enumerate(commands):
                require(command['exitCode'] == (1 if index == len(commands) - 1 else 0) and not command['timedOut'],
                        'opaque premise: unrelated command failure')
                _read(output, command['stdout'])
                _read(output, command['stderr'])
            diagnosis = ''.join(_read(output, commands[-1][key]).read_text() for key in ('stdout', 'stderr'))
            require('Sapling consumer regained opaque meaning' in diagnosis and
                    'HistoricalPrimitives.saplingAppend' in diagnosis,
                    'opaque premise: no targeted dependency diagnosis')
            continue
        if name in OMISSIONS:
            edit = OMISSIONS[name]
            source(row['original'], edit.path)
            source(row['guard'], GUARD)
            original = _read(output, row['original']).read_text()
            _check_patch(output, row['patch'], (edit,), {edit.path: original})
            require(_read(output, row['mutant']).read_text() == apply_edit(original, edit),
                    f'{name}: wrong edit')
            for key in ('guard', 'patch', 'module'):
                _read(output, row[key])
            root_name = 'finishM' if name == 'omitted-staged-checker' else 'finish'
            marker = (f'sapling-finisher Zcash.Validation.Historical.MixedBlockValidation.{root_name} '
                      'omits Zcash.Validation.Historical.SaplingTreeValidation.plan')
            require(row['marker'] == marker, f'{name}: wrong diagnostic')
            commands = row['commands']
            for index, command in enumerate(commands):
                require(command['exitCode'] == (1 if index == len(commands) - 1 else 0) and not command['timedOut'],
                        f'{name}: unrelated command failure')
                _read(output, command['stdout'])
                _read(output, command['stderr'])
            diagnosis = ''.join(_read(output, commands[-1][key]).read_text() for key in ('stdout', 'stderr'))
            require(marker in diagnosis, f'{name}: no targeted dependency diagnosis')
            continue
        if name in CONTROL_CASES or name in SOURCE_MUTATIONS:
            if name in CONTROL_CASES:
                edit, _, expected, actual = CONTROL_CASES[name]
            else:
                edit = Edit(OCCURRENCES, 'def fromBlockView ', 'fromViews 0 parentCount view.transactions',
                            SOURCE_MUTATIONS[name])
                raw = _read(output, row['block']).read_bytes()
                expected = _source_expectation(raw)
                actual = _source_mutant(name, expected)
                query = json.loads(_read(output, row['input']).read_text())
                require(query == {'sourceHex': raw.hex(), 'start': 0, 'limit': len(raw), 'parentCount': 7},
                        f'{name}: source input differs')
            source(row['original'], edit.path)
            source(row['witness'], CONTROL_CASES[name][1] if name in CONTROL_CASES else WITNESS)
            original = _read(output, row['original']).read_text()
            _check_patch(output, row['patch'], (edit,), {edit.path: original})
            require(_read(output, row['mutant']).read_text() == apply_edit(original, edit),
                    f'{name}: wrong edit')
            for key in ('witness', 'patch', 'module'):
                _read(output, row[key])
            require(row['expected'] == expected and row['actual'] == actual and expected != actual,
                    f'{name}: wrong observation')
            commands = row['commands']
            for command in commands:
                require(command['exitCode'] == 0 and not command['timedOut'], f'{name}: failed command')
                _read(output, command['stdout'])
                _read(output, command['stderr'])
            require(json.loads(_read(output, commands[0]['stdout']).read_text()) == expected and
                    json.loads(_read(output, commands[-1]['stdout']).read_text()) == actual,
                    f'{name}: transcript does not substantiate outcome')
            continue
        if name in PARAMETERS:
            edits = PARAMETERS[name]
            paths = list(dict.fromkeys(edit.path for edit in edits))
            require([item['path'] for item in row['sources']] == paths, f'{name}: source inventory')
            source(row['witness'], PARAMETER_WITNESS)
            _check_patch(output, row['patch'], edits,
                         {item['path']: _read(output, item['original']).read_text() for item in row['sources']})
            for item in row['sources']:
                source(item['original'], item['path'])
                original = _read(output, item['original']).read_text()
                for edit in edits:
                    if edit.path == item['path']:
                        original = apply_edit(original, edit)
                require(_read(output, item['mutant']).read_text() == original, f'{name}: wrong edit')
            _read(output, row['witness'])
            _read(output, row['patch'])
            require(len(row['modules']) == 2, f'{name}: module inventory')
            for module in row['modules']:
                _read(output, module)
            expected, actual = _parameter_expectation(), _parameter_expectation(name)
            require(row['expected'] == expected and row['actual'] == actual and expected != actual,
                    f'{name}: wrong parameter distinction')
            commands = row['commands']
            for command in commands:
                require(command['exitCode'] == 0 and not command['timedOut'], f'{name}: failed command')
                _read(output, command['stdout'])
                _read(output, command['stderr'])
            require(json.loads(_read(output, commands[0]['stdout']).read_text()) == expected and
                    json.loads(_read(output, commands[-1]['stdout']).read_text()) == actual,
                    f'{name}: transcript does not substantiate outcome')
            continue
        edit, query, mutant_expected = CASES[name]
        require(json.loads(_read(output, row['input']).read_text()) == query, f'{name}: input changed')
        source(row['original'], edit.path)
        source(row['witness'], WITNESS)
        original = _read(output, row['original']).read_text()
        _check_patch(output, row['patch'], (edit,), {edit.path: original})
        require(_read(output, row['mutant']).read_text() == apply_edit(original, edit),
                f'{name}: wrong edit')
        for key in ('witness', 'patch', 'module'):
            _read(output, row[key])
        expected = _expected(query)
        require(row['expected'] == expected and row['actual'] == mutant_expected and expected != mutant_expected,
                f'{name}: wrong expectations or outcome')
        commands = row['commands']
        for command in commands:
            require(command['exitCode'] == 0 and not command['timedOut'], f'{name}: failed command')
            _read(output, command['stdout'])
            _read(output, command['stderr'])
        require(json.loads(_read(output, commands[0]['stdout']).read_text()) == expected and
                json.loads(_read(output, commands[-1]['stdout']).read_text()) == mutant_expected,
                f'{name}: transcript does not substantiate outcome')
    return list(IDS)
