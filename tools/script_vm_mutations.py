"""Isolated, executable Script VM semantic mutation controls.

The witness uses fixed, hand-derived outcomes and a deterministic primitive
schedule. It is not a native cryptographic or acceptance observation.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from historical_mutation import Edit, apply_edit
from lean_artifacts import module_files, search_path
from lean_header import read_header
from observations import identity
from v5_wire_mutations import compilation_order, mutation_closure, seed_overlay

VM = 'Zcash/Pools/Transparent/Script/VM/'
EXEC = VM + 'Exec.lean'
SIGN = VM + 'SigningExec.lean'
SPEC = VM + 'Spec.lean'
DIGEST = 'Zcash/Validation/Historical/ScriptDigestSpec.lean'
WITNESS = 'Tests/ScriptVMMutationWitness.lean'
CALLER = 'Zcash/Validation/Historical/MixedBlockValidationExec.lean'
CALLER_PROOF = 'Zcash/Validation/Historical/MixedBlockValidationProofs.lean'
CALLER_EDIT = Edit(CALLER, 'def finish ', 'let _ ← (ScriptExecution.check blake scope.commitments.projection scope.prepared receipts).mapError .scriptExecution', 'let _ := ()')
CALLER_ID = 'absent-interpreter-caller'
PRINCIPAL = 'Zcash/Chain/Historical/ScriptExecutionProofs.lean'
DEPENDENCIES = 'Tests/ScriptVMDependencies.lean'
PREMISE_ID = 'whole-script-premise'
# Propagate the forbidden premise into both callers. The guard must fail on
# the elaborated dependency, not on an application with the old arity.
PREMISE_EDITS = [
    Edit(PRINCIPAL, 'theorem '+name+' ', header, header+'\n'
         '    (valid : Sigops.ScriptValidity) (nativeContext : NativeBlockContext)\n'
         '    (_whole : Sigops.ValidScriptReplies valid nativeContext '+result+'.receipts)')
    for name, header, result in (
        ('accepted_history', 'theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}', 'accepted'),
        ('retained_history', 'theorem retained_history {s q} {path : Path} {edge : Edge}', 'edge.result'),
        ('concrete_input', 'theorem concrete_input {blocks}', 'accepted'))
] + [
    Edit(PRINCIPAL, 'theorem '+name+' ', 'accepted_history '+history,
         'accepted_history valid nativeContext _whole '+history)
    for name, history in (('retained_history','prior.mixed'), ('concrete_input','history step.mixed'))
]
PREFIX = 'Zcash.Pools.Transparent.Script.VM.Failure.'
EXPECTED = {
    'small-integer': '("ok", [])',
    'cltv': f'("{PREFIX}lockTime", [])',
    'p2sh-redeem': f'("{PREFIX}falseTop", [])',
    'false-result': f'("{PREFIX}falseTop", [(0, 0, 1)])',
    'multisig-order': f'("{PREFIX}falseTop", [(0, 0, 2), (0, 1, 1)])',
    'previous-script': '[[169, 20, 42, 135], [82]]',
    'signature-tag': '1',
    'unlock-tag': '[1]',
    'policy-Zcash.Pools.Transparent.Script.VM.Policy.sprout': '("ok", [(0, 0, 1)])',
    'policy-Zcash.Pools.Transparent.Script.VM.Policy.zip': '("ok", [(0, 0, 1)])',
    'policy-Zcash.Pools.Transparent.Script.VM.Policy.modern': f'("{PREFIX}hashType", [(0, 0, 1)])',
}
MUTANTS = {
    'skipped-p2sh': ([Edit(EXEC, 'def execute ', 'if Script.IsP2SH lock then', 'if false then')], 'p2sh-redeem', '("ok", [])'),
    'small-integer': ([Edit(EXEC, 'def advance ', 'encodeNumber (Int.ofNat (op - 80))', 'encodeNumber (Int.ofNat (op - 81))')], 'small-integer', f'("{PREFIX}falseTop", [])'),
    'ignored-false-result': ([Edit(SIGN, 'def signing ', 'finish site l.ops l.tail l.multi b', 'finish site l.ops l.tail l.multi true')], 'false-result', '("ok", [(0, 0, 1)])'),
    'omitted-cltv': ([Edit(EXEC, 'def advance ', 'if op == 177 then\n    match s.stack with', 'if op == 177 then return checked next\n  if false then\n    match s.stack with')], 'cltv', '("ok", [])'),
    'reordered-multisig': ([Edit(SIGN, 'def signingLayout ', 'rest.take nk, remaining.take ns', '(rest.take nk).reverse, remaining.take ns')], 'multisig-order', f'("{PREFIX}falseTop", [(0, 0, 1), (0, 1, 2)])'),
    'coupled-small-integer': ([Edit(EXEC, 'def advance ', 'encodeNumber (Int.ofNat (op - 80))', 'encodeNumber (Int.ofNat (op - 81))'),
                               Edit(SPEC, 'inductive InstructionEffect ', 'encodeNumber (Int.ofNat (ins.opcode - 80))', 'encodeNumber (Int.ofNat (ins.opcode - 81))')], 'small-integer', f'("{PREFIX}falseTop", [])'),
    'wrong-previous-script': ([Edit(DIGEST, 'def context ', '(.transparent input (Int.ofNat trial.tag.toNat)) previous',
        '(.transparent input (Int.ofNat trial.tag.toNat)) (previous.map fun output => { output with scriptPubKey := trial.candidate.site.program })')],
        'previous-script', '[[81], [81]]'),
    'last-byte-scriptsig-tag': ([Edit(SIGN, 'def checkCandidate ', '.verify trial (fun b => next (.ok b))',
        '.verify { trial with tag := c.site.program.data.back! } (fun b => next (.ok b))')],
        'unlock-tag', '[131]'),
}
IDS = (*MUTANTS, CALLER_ID, PREMISE_ID)


def _command(cwd: Path, env: dict, args: list[str], out: Path, label: str, *, expected_exit: int = 0) -> dict:
    result = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True, timeout=120)
    stdout, stderr = out / (label + '.stdout'), out / (label + '.stderr')
    stdout.write_text(result.stdout)
    stderr.write_text(result.stderr)
    if result.returncode != expected_exit:
        raise RuntimeError(f'{label} failed ({result.returncode}): {result.stdout}\n{result.stderr}')
    return {'argv': args, 'exit': result.returncode, 'stdout': identity(stdout), 'stderr': identity(stderr),
            'cwd': str(cwd), 'leanPath': env['LEAN_PATH']}


def _parse(text: str) -> dict:
    return dict(line.split(': ', 1) for line in text.splitlines())


def _spec(name):
    if name == CALLER_ID:
        return (CALLER_EDIT,), CALLER_PROOF, None, None
    if name == PREMISE_ID:
        return PREMISE_EDITS, DEPENDENCIES, None, None
    edits, target, changed = MUTANTS[name]
    return edits, WITNESS, target, changed


def _plan(lean_dir, edits, witness):
    changed = {Path(edit.path) for edit in edits}
    consumer = Path(witness)
    affected = mutation_closure(lean_dir, changed, changed | {consumer})
    return compilation_order(lean_dir, affected - {consumer})


def _label(path):
    return 'compile-' + path.with_suffix('').as_posix().replace('/', '-')


def _group(source, module, destination):
    paths = module_files(module)
    required = paths if read_header(source.read_text()).is_module else {'.olean': module}
    records = {}
    for suffix, path in required.items():
        if not path.is_file() or path.is_symlink():
            raise ValueError(f'missing or stale module artifact: {path}')
        target = Path(str(destination) + suffix)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        records[suffix] = identity(target)
    return records


def _snapshots(lean_dir, root, paths, case, label, *, original=False):
    selected = []
    for path in paths:
        module = (root / path).with_suffix('.olean')
        suffixes = module_files(module)
        required = suffixes if read_header((lean_dir / path).read_text()).is_module else {'.olean': module}
        artifacts = {}
        for suffix, candidate in required.items():
            if not candidate.is_file() or (not original and candidate.is_symlink()):
                raise ValueError(f'missing or stale selected module artifact: {candidate}')
            destination = case / 'selected' / label / path.with_suffix('')
            dest = Path(str(destination) + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(candidate, dest)
            artifacts[suffix] = identity(dest)
        selected.append({'module': path.as_posix(), 'role': 'original-build' if original else 'overlay',
                         'artifacts': artifacts})
    return selected


def _diagnosis(name, command):
    text = ''.join(Path(command[key]['path']).read_text() for key in ('stdout', 'stderr'))
    if name == CALLER_ID:
        return ('error: unsolved goals' in text and 'gate : ScriptExecution.check' in text
                and '⊢ Except.error e = Except.ok ()' in text)
    return 'error:' in text and 'depends on Zcash.Validation.Historical.Sigops.ValidScriptReplies' in text


def run(root: Path, output: Path) -> list[str]:
    root, output = root.resolve(), output.resolve()
    out = output / 'mutations'
    out.mkdir(parents=True, exist_ok=False)
    lean_dir = root / 'lean'
    cache = lean_dir / '.lake/build/lib/lean'
    lake = os.environ.get('ZPOON_LAKE', 'lake')
    prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=lean_dir, text=True).strip()
    lean = str(Path(prefix) / 'bin/lean')
    env = {**os.environ, 'LEAN_PATH': search_path(lean_dir, cache)}
    baseline = _command(lean_dir, env, [lean, '--run', str(lean_dir / WITNESS)], out, 'baseline')
    if _parse(Path(baseline['stdout']['path']).read_text()) != EXPECTED:
        raise RuntimeError('baseline disagrees with hand-derived expectations')
    rows = []
    for name in IDS:
        edits, witness, target, changed = _spec(name)
        case = out / name
        case.mkdir()
        paths = _plan(lean_dir, edits, witness)
        guard = target is None
        baseline_selected = _snapshots(lean_dir, cache, paths, case, 'baseline', original=True)
        baseline_command = _command(lean_dir, env, [lean, *([] if guard else ['--run']),
                                                    str(lean_dir / witness)], case, 'baseline')
        with tempfile.TemporaryDirectory(prefix='script-vm-mutant-') as temp:
            sandbox = Path(temp).resolve()
            overlay = sandbox / 'lib'
            overlay.mkdir()
            seed_overlay(cache, overlay, {p.with_suffix('.olean') for p in paths} |
                         {Path(witness).with_suffix('.olean')})
            menv = {**env, 'LEAN_PATH': search_path(lean_dir, overlay)}
            modules, commands = [], [baseline_command]
            for path in paths:
                original = lean_dir / path
                text = original.read_text()
                for edit in edits:
                    if edit.path == path.as_posix():
                        text = apply_edit(text, edit)
                source = sandbox / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text(text)
                retained = case / 'source' / path
                retained.parent.mkdir(parents=True, exist_ok=True)
                retained.write_text(text)
                module = (overlay / path).with_suffix('.olean')
                module.parent.mkdir(parents=True, exist_ok=True)
                label = _label(path)
                selected = _snapshots(lean_dir, overlay, paths[:len(modules)], case, label)
                command = _command(sandbox, menv, [lean, f'--root={sandbox}', '-o', str(module), str(source)],
                                   case, label)
                command['selected'] = selected
                commands.append(command)
                group = _group(source, module, case / 'rebuilt' / path.with_suffix(''))
                modules.append({'path': path.as_posix(), 'original': identity(original),
                                'source': identity(retained), 'artifacts': group})
            selected = _snapshots(lean_dir, overlay, paths, case, 'consumer')
            command = _command(sandbox, menv, [lean, *([] if guard else ['--run']), str(lean_dir / witness)],
                               case, 'consumer', expected_exit=1 if guard else 0)
            command['selected'] = selected
            commands.append(command)
            if guard:
                if not _diagnosis(name, command):
                    raise RuntimeError(f'{name}: intended proof guard was not diagnosed')
                actual = None
            else:
                actual = _parse(Path(command['stdout']['path']).read_text())
                if set(actual) != set(EXPECTED) or actual[target] != changed or actual[target] == EXPECTED[target]:
                    raise RuntimeError(f'{name}: wrong behavioral result: {actual}')
        rows.append({'id': name, 'target': target, 'changed': changed, 'actual': actual,
                     'witness': identity(lean_dir / witness), 'modules': modules,
                     'baselineSelected': baseline_selected, 'commands': commands})
    report = {'schema': 2, 'compiler': identity(Path(lean)), 'witness': identity(lean_dir / WITNESS),
              'baseline': baseline, 'expected': EXPECTED, 'cases': rows}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    check(output)
    return list(IDS)


def _check_selected(entries, paths, case, label, modules, lean_dir, verify, *, original=False):
    if not isinstance(entries, list) or len(entries) != len(paths):
        raise ValueError('missing selected modules')
    for index, (entry, path) in enumerate(zip(entries, paths, strict=True)):
        if entry.get('module') != path.as_posix() or entry.get('role') != ('original-build' if original else 'overlay'):
            raise ValueError('wrong selected module role')
        required = module_files(Path('x.olean')) if read_header((lean_dir / path).read_text()).is_module else {'.olean': None}
        group = entry.get('artifacts')
        if not isinstance(group, dict) or set(group) != set(required):
            raise ValueError('missing selected module artifact roles')
        for suffix, record in group.items():
            verify(record, Path(str(case / 'selected' / label / path.with_suffix('')) + suffix))
            if not original:
                produced = modules[index]['artifacts'][suffix]
                if (record['sha256'], record['bytes']) != (produced['sha256'], produced['bytes']):
                    raise ValueError('selected artifact differs from rebuilt module')


def check(output: Path, resolve=lambda path: Path(path), *, compiler=None) -> list[str]:
    out = Path(output) / 'mutations'
    report = json.loads((out / 'report.json').read_text())
    if report['schema'] != 2 or report['expected'] != EXPECTED or [r['id'] for r in report['cases']] != list(IDS):
        raise ValueError('mutation inventory or fixed expectations changed')

    def verify(record, at=None):
        path = Path(resolve(record['path']))
        current = identity(path)
        if current['sha256'] != record['sha256'] or current['bytes'] != record['bytes']:
            raise ValueError(f'mutation evidence changed: {path}')
        if at is not None and path != at:
            raise ValueError('substituted mutation evidence role')
        return path

    if compiler is not None and report['compiler'] != compiler:
        raise ValueError('mutation compiler identity changed')
    compiler = report['compiler']
    verify(compiler)
    witness = verify(report['witness'])
    lean_dir = witness.parent.parent
    if not report['witness']['path'].endswith('/lean/' + WITNESS):
        raise ValueError('wrong baseline witness role')
    baseline = report['baseline']
    for stream in ('stdout', 'stderr'):
        verify(baseline[stream], out / ('baseline.' + stream))
    original_lean = str(Path(report['witness']['path']).parent.parent)
    cache = str(Path(original_lean) / '.lake/build/lib/lean')
    if (baseline['argv'] != [compiler['path'], '--run', report['witness']['path']]
            or baseline['cwd'] != original_lean or baseline['leanPath'] != cache
            or baseline['exit'] != 0 or _parse(Path(resolve(baseline['stdout']['path'])).read_text()) != EXPECTED):
        raise ValueError('baseline result changed')

    for row in report['cases']:
        name = row['id']
        edits, witness_path, target, changed = _spec(name)
        case = out / name
        paths = _plan(lean_dir, edits, witness_path)
        modules, commands = row['modules'], row['commands']
        if (row['target'], row['changed']) != (target, changed) or len(modules) != len(paths) or len(commands) != len(paths) + 2:
            raise ValueError('mutation source or command inventory changed')
        original_witness = verify(row['witness'])
        if original_witness != lean_dir / witness_path:
            raise ValueError('wrong mutation witness')
        _check_selected(row['baselineSelected'], paths, case, 'baseline', modules, lean_dir, verify, original=True)
        for index, (path, module) in enumerate(zip(paths, modules, strict=True)):
            if module['path'] != path.as_posix():
                raise ValueError('wrong rebuilt closure')
            original = verify(module['original'])
            if original != lean_dir / path:
                raise ValueError('wrong original module')
            text = original.read_text()
            for edit in edits:
                if edit.path == path.as_posix():
                    text = apply_edit(text, edit)
            if verify(module['source'], case / 'source' / path).read_text() != text:
                raise ValueError('retained mutant does not implement specified edit')
            required = module_files(Path('x.olean')) if read_header(text).is_module else {'.olean': None}
            group = module['artifacts']
            if not isinstance(group, dict) or set(group) != set(required):
                raise ValueError('missing rebuilt module artifact roles')
            for suffix, record in group.items():
                verify(record, Path(str(case / 'rebuilt' / path.with_suffix('')) + suffix))
            if any(edit.path == path.as_posix() for edit in edits):
                baseline_group = row['baselineSelected'][index]['artifacts']
                if not any((baseline_group[s]['sha256'], baseline_group[s]['bytes']) !=
                           (group[s]['sha256'], group[s]['bytes']) for s in group):
                    raise ValueError('stale original module group')
            _check_selected(commands[index + 1].get('selected'), paths[:index], case, _label(path), modules, lean_dir, verify)
        _check_selected(commands[-1].get('selected'), paths, case, 'consumer', modules, lean_dir, verify)
        sandbox = commands[1]['cwd']
        if not Path(sandbox).is_absolute() or sandbox == original_lean:
            raise ValueError('invalid mutation sandbox')
        for index, command in enumerate(commands):
            label = 'baseline' if index == 0 else ('consumer' if index == len(commands) - 1 else _label(paths[index - 1]))
            expected_exit = 1 if target is None and index == len(commands) - 1 else 0
            if index == 0:
                argv = [compiler['path'], *([] if target is None else ['--run']), row['witness']['path']]
            elif index == len(commands) - 1:
                argv = [compiler['path'], *([] if target is None else ['--run']), row['witness']['path']]
            else:
                path = paths[index - 1]
                argv = [compiler['path'], '--root=' + sandbox, '-o',
                        str((Path(sandbox) / 'lib' / path).with_suffix('.olean')), str(Path(sandbox) / path)]
            if (command['exit'] != expected_exit or command['argv'] != argv
                    or command['cwd'] != (original_lean if index == 0 else sandbox)
                    or command['leanPath'] != (cache if index == 0 else str(Path(sandbox) / 'lib'))):
                raise ValueError('wrong mutation command or isolation')
            for stream in ('stdout', 'stderr'):
                verify(command[stream], case / (label + '.' + stream))
        if target is not None and _parse(verify(commands[0]['stdout']).read_text()) != EXPECTED:
            raise ValueError('case baseline result changed')
        if target is None:
            diagnosis = ''.join(verify(commands[-1][key]).read_text() for key in ('stdout', 'stderr'))
            if name == CALLER_ID:
                valid = ('error: unsolved goals' in diagnosis and 'gate : ScriptExecution.check' in diagnosis
                         and '⊢ Except.error e = Except.ok ()' in diagnosis)
            else:
                valid = 'error:' in diagnosis and 'depends on Zcash.Validation.Historical.Sigops.ValidScriptReplies' in diagnosis
            if not valid:
                raise ValueError('targeted proof diagnosis missing')
        else:
            actual = _parse(verify(commands[-1]['stdout']).read_text())
            if (actual != row['actual'] or set(actual) != set(EXPECTED) or actual[target] != changed
                    or actual[target] == EXPECTED[target]):
                raise ValueError('incorrect mutant result')
    return list(IDS)


