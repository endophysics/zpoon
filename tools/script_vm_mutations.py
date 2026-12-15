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
from observations import identity

VM = 'Zcash/Pools/Transparent/Script/VM/'
EXEC = VM + 'Exec.lean'
SIGN = VM + 'SigningExec.lean'
SPEC = VM + 'Spec.lean'
DIGEST = 'Zcash/Validation/Historical/ScriptDigestSpec.lean'
WITNESS = 'Tests/ScriptVMMutationWitness.lean'
CALLER = 'Zcash/Validation/Historical/MixedBlockValidationExec.lean'
CALLER_PROOF = 'Zcash/Validation/Historical/MixedBlockValidationProofs.lean'
CALLERS = {
    'absent-interpreter-caller': Edit(CALLER, 'def finish ',
        'let _ ← (ScriptExecution.check blake scope.commitments.projection scope.prepared receipts).mapError .scriptExecution',
        'let _ := ()'),
    'absent-staged-interpreter-caller': Edit(CALLER, 'def finishM ',
        'let _ ← ExceptT.mk ((·.mapError Error.scriptExecution) <$>\n'
        '      ScriptExecution.checkM exchange job scope.commitments.projection scope.prepared receipts)',
        'let _ := ()'),
}
PRINCIPAL = 'Zcash/Chain/Historical/ScriptExecutionProofs.lean'
DEPENDENCIES = 'Tests/ScriptVMDependencies.lean'
PREMISE_ID = 'whole-script-premise'
PREMISE_EDIT = Edit(PRINCIPAL, 'theorem accepted_history ',
    'theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}',
    'theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}\n'
    '    (valid : Sigops.ScriptValidity) (nativeContext : NativeBlockContext)\n'
    '    (_whole : Sigops.ValidScriptReplies valid nativeContext accepted.receipts)')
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
IDS = (*MUTANTS, *CALLERS, PREMISE_ID)


def _command(cwd: Path, env: dict, args: list[str], out: Path, label: str, *, expected_exit: int = 0) -> dict:
    result = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True, timeout=120)
    stdout, stderr = out / (label + '.stdout'), out / (label + '.stderr')
    stdout.write_text(result.stdout)
    stderr.write_text(result.stderr)
    if result.returncode != expected_exit:
        raise RuntimeError(f'{label} failed ({result.returncode}): {result.stdout}\n{result.stderr}')
    return {'argv': args, 'exit': result.returncode, 'stdout': identity(stdout), 'stderr': identity(stderr)}


def _parse(text: str) -> dict:
    return dict(line.split(': ', 1) for line in text.splitlines())


def _diagnose_caller(diagnostic, edit):
    gate = 'ScriptExecution.checkM' if edit.declaration == 'def finishM ' else 'ScriptExecution.check'
    if ('error: unsolved goals' not in diagnostic or f'gate : {gate} ' not in diagnostic
            or '⊢ Except.error e = Except.ok ()' not in diagnostic):
        raise ValueError(f'caller proof did not fail at {gate}: {diagnostic}')


def _caller_control(lean_dir: Path, out: Path, lean: str, env: dict, name: str, edit: Edit) -> dict:
    case = out / name
    case.mkdir()
    baseline = _command(lean_dir, env, [lean, str(lean_dir / CALLER_PROOF)], case, 'baseline-proof')
    original = lean_dir / CALLER
    proof = lean_dir / CALLER_PROOF
    with tempfile.TemporaryDirectory(prefix='script-caller-mutant-') as temp:
        sandbox = Path(temp)
        overlay = sandbox / 'lib'
        cache = lean_dir / '.lake/build/lib/lean'
        module = Path(CALLER).with_suffix('.olean')
        def exclude(directory, names):
            relative = Path(directory).relative_to(cache)
            return {name for name in names if relative == module.parent and name.startswith(module.name)}
        shutil.copytree(cache, overlay, copy_function=os.symlink, ignore=exclude)
        menv = {**env, 'LEAN_PATH': str(overlay)}
        source = sandbox / CALLER
        source.parent.mkdir(parents=True, exist_ok=True)
        text = apply_edit(original.read_text(), edit)
        source.write_text(text)
        retained = case / 'mutant.lean'
        retained.write_text(text)
        compiled = overlay / module
        compiled.parent.mkdir(parents=True, exist_ok=True)
        compile_command = _command(sandbox, menv, [lean, f'--root={sandbox}', '-o', str(compiled), str(source)], case, 'compile-caller')
        saved = case / 'mutant.olean'
        shutil.copyfile(compiled, saved)
        failed = _command(lean_dir, menv, [lean, str(proof)], case, 'mutant-proof', expected_exit=1)
        diagnostic = Path(failed['stdout']['path']).read_text() + Path(failed['stderr']['path']).read_text()
        _diagnose_caller(diagnostic, edit)
        return {'id': name, 'original': identity(original), 'proof': identity(proof),
                'source': identity(retained), 'module': identity(saved),
                'commands': [baseline, compile_command, failed]}


def _premise_control(lean_dir: Path, out: Path, lean: str, env: dict) -> dict:
    case = out / PREMISE_ID
    case.mkdir()
    original = lean_dir / PRINCIPAL
    guard = lean_dir / DEPENDENCIES
    baseline = _command(lean_dir, env, [lean, str(guard)], case, 'baseline-guard')
    with tempfile.TemporaryDirectory(prefix='script-premise-mutant-') as temp:
        sandbox = Path(temp)
        overlay = sandbox / 'lib'
        cache = lean_dir / '.lake/build/lib/lean'
        module = Path(PRINCIPAL).with_suffix('.olean')
        def exclude(directory, names):
            relative = Path(directory).relative_to(cache)
            return {name for name in names if relative == module.parent and name.startswith(module.name)}
        shutil.copytree(cache, overlay, copy_function=os.symlink, ignore=exclude)
        menv = {**env, 'LEAN_PATH': str(overlay)}
        source = sandbox / PRINCIPAL
        source.parent.mkdir(parents=True, exist_ok=True)
        text = apply_edit(original.read_text(), PREMISE_EDIT)
        source.write_text(text)
        retained = case / 'mutant.lean'
        retained.write_text(text)
        compiled = overlay / module
        compiled.parent.mkdir(parents=True, exist_ok=True)
        build = _command(sandbox, menv, [lean, f'--root={sandbox}', '-o', str(compiled), str(source)], case, 'compile-principal')
        saved = case / 'mutant.olean'
        shutil.copyfile(compiled, saved)
        failed = _command(lean_dir, menv, [lean, str(guard)], case, 'mutant-guard', expected_exit=1)
        diagnostic = Path(failed['stdout']['path']).read_text() + Path(failed['stderr']['path']).read_text()
        if 'error:' not in diagnostic or 'depends on Zcash.Validation.Historical.Sigops.ValidScriptReplies' not in diagnostic:
            raise RuntimeError('whole-Script premise was not diagnosed by the principal guard: ' + diagnostic)
        return {'id': PREMISE_ID, 'original': identity(original), 'guard': identity(guard),
                'source': identity(retained), 'module': identity(saved),
                'commands': [baseline, build, failed]}


def run(root: Path, output: Path) -> list[str]:
    root, output = root.resolve(), output.resolve()
    out = output / 'mutations'
    out.mkdir(parents=True, exist_ok=False)
    lean_dir = root / 'lean'
    cache = lean_dir / '.lake/build/lib/lean'
    lean = shutil.which('lean')
    if not lean:
        raise RuntimeError('Lean executable not found')
    prefix = subprocess.check_output([lean, '--print-prefix'], cwd=lean_dir, text=True).strip()
    lean = str(Path(prefix) / 'bin/lean')
    env = {**os.environ, 'LEAN_PATH': str(cache)}
    baseline = _command(lean_dir, env, [lean, '--run', str(lean_dir / WITNESS)], out, 'baseline')
    if _parse(Path(baseline['stdout']['path']).read_text()) != EXPECTED:
        raise RuntimeError('baseline disagrees with hand-derived expectations')
    rows = []
    for name, (edits, target, changed) in MUTANTS.items():
        case = out / name
        case.mkdir()
        commands = []
        with tempfile.TemporaryDirectory(prefix='script-vm-mutant-') as temp:
            sandbox = Path(temp)
            overlay = sandbox / 'lib'
            paths = {e.path for e in edits}
            if SIGN in paths:
                paths.add(EXEC)
            # Lean selects a module root as a whole; expose the unchanged cache
            # through links, excluding every rebuilt module and its sidecars.
            omitted = [Path(p).with_suffix('.olean') for p in paths]
            def exclude(directory, names):
                relative = Path(directory).relative_to(cache)
                return {name for name in names if any(
                    relative == module.parent and name.startswith(module.name) for module in omitted)}
            shutil.copytree(cache, overlay, copy_function=os.symlink, ignore=exclude)
            menv = {**env, 'LEAN_PATH': str(overlay)}
            # The imported executable must be rebuilt before the altered specification.
            ordered = [p for p in (SIGN, EXEC, SPEC, DIGEST) if p in paths]
            originals, retained = [], []
            for path in ordered:
                original = lean_dir / path
                originals.append(identity(original))
                text = original.read_text()
                for edit in edits:
                    if edit.path == path:
                        text = apply_edit(text, edit)
                source = sandbox / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text(text)
                retained_source = case / path
                retained_source.parent.mkdir(parents=True, exist_ok=True)
                retained_source.write_text(text)
                retained.append(identity(retained_source))
                module = overlay / Path(path).with_suffix('.olean')
                module.parent.mkdir(parents=True, exist_ok=True)
                commands.append(_command(sandbox, menv, [lean, f'--root={sandbox}', '-o', str(module), str(source)], case, 'compile-' + Path(path).stem))
                saved_module = case / (Path(path).stem + '.olean')
                shutil.copyfile(module, saved_module)
                retained.append(identity(saved_module))
            commands.append(_command(sandbox, menv, [lean, '--run', str(lean_dir / WITNESS)], case, 'execute'))
            actual = _parse(Path(commands[-1]['stdout']['path']).read_text())
            if set(actual) != set(EXPECTED) or actual[target] != changed or actual[target] == EXPECTED[target]:
                raise RuntimeError(f'{name}: wrong behavioral result: {actual}')
            rows.append({'id': name, 'target': target, 'changed': changed, 'actual': actual,
                         'paths': ordered, 'originals': originals, 'retained': retained, 'commands': commands})
    callers = [_caller_control(lean_dir, out, lean, env, name, edit) for name, edit in CALLERS.items()]
    premise = _premise_control(lean_dir, out, lean, env)
    report = {'schema': 2, 'compiler': identity(Path(lean)), 'witness': identity(lean_dir / WITNESS), 'baseline': baseline,
              'expected': EXPECTED, 'cases': rows, 'callers': callers, 'premise': premise}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    check(output)
    return list(IDS)


def check(output: Path, resolve=lambda path: Path(path)) -> list[str]:
    out = Path(output) / 'mutations'
    report = json.loads((out / 'report.json').read_text())
    if (report['schema'] != 2 or report['expected'] != EXPECTED or [r['id'] for r in report['cases']] != list(MUTANTS)
            or [r['id'] for r in report['callers']] != list(CALLERS)):
        raise ValueError('mutation inventory or fixed expectations changed')
    def verify(record):
        path = Path(resolve(record['path']))
        current = identity(path)
        if current['sha256'] != record['sha256'] or current['bytes'] != record['bytes']:
            raise ValueError(f'mutation evidence changed: {path}')
    verify(report['compiler'])
    verify(report['witness'])
    for command in ([report['baseline']] + [c for row in report['cases'] for c in row['commands']]
                    + [c for caller in report['callers'] for c in caller['commands'][:2]]
                    + report['premise']['commands'][:2]):
        if command['exit'] != 0:
            raise ValueError('unsuccessful mutation command')
        verify(command['stdout']); verify(command['stderr'])
    if _parse(Path(resolve(report['baseline']['stdout']['path'])).read_text()) != EXPECTED:
        raise ValueError('baseline result changed')
    for row in report['cases']:
        edits, target, changed = MUTANTS[row['id']]
        paths = {edit.path for edit in edits}
        if SIGN in paths:
            paths.add(EXEC)
        ordered = [p for p in (SIGN, EXEC, SPEC, DIGEST) if p in paths]
        if row['paths'] != ordered or len(row['originals']) != len(ordered) or len(row['retained']) != 2 * len(ordered) or len(row['commands']) != len(ordered) + 1:
            raise ValueError('mutation source or command inventory changed')
        if row['target'] != target or row['changed'] != changed or row['actual'].get(target) != changed:
            raise ValueError('incorrect mutant result')
        if _parse(Path(resolve(row['commands'][-1]['stdout']['path'])).read_text()) != row['actual']:
            raise ValueError('mutant result does not match retained output')
        for record in row['originals'] + row['retained']:
            verify(record)
        for i, path in enumerate(ordered):
            original = Path(resolve(row['originals'][i]['path']))
            if not row['originals'][i]['path'].endswith('/lean/' + path):
                raise ValueError('incorrect original module')
            source = original.read_text()
            for edit in edits:
                if edit.path == path:
                    source = apply_edit(source, edit)
            retained = Path(resolve(row['retained'][2 * i]['path']))
            if retained.read_text() != source:
                raise ValueError('retained mutant does not implement specified edit')
        if set(row['actual']) != set(EXPECTED):
            raise ValueError('mutant witness inventory changed')
    for caller in report['callers']:
        edit = CALLERS[caller['id']]
        commands = caller['commands']
        if (len(commands) != 3 or commands[2]['exit'] != 1
                or not caller['original']['path'].endswith('/lean/' + CALLER)
                or not caller['proof']['path'].endswith('/lean/' + CALLER_PROOF)
                or commands[0]['argv'] != commands[2]['argv'] or commands[2]['argv'][-1] != caller['proof']['path']):
            raise ValueError('caller proof control missing')
        for record in (caller['original'], caller['proof'], caller['source'], caller['module'],
                       commands[2]['stdout'], commands[2]['stderr']):
            verify(record)
        original = Path(resolve(caller['original']['path'])).read_text()
        if Path(resolve(caller['source']['path'])).read_text() != apply_edit(original, edit):
            raise ValueError('caller mutant differs from specified edit')
        _diagnose_caller(''.join(Path(resolve(commands[2][key]['path'])).read_text()
                                 for key in ('stdout', 'stderr')), edit)
    premise = report['premise']
    if premise['id'] != PREMISE_ID or len(premise['commands']) != 3 or premise['commands'][2]['exit'] != 1:
        raise ValueError('whole-Script premise control missing')
    for record in (premise['original'], premise['guard'], premise['source'], premise['module'],
                   premise['commands'][2]['stdout'], premise['commands'][2]['stderr']):
        verify(record)
    if Path(resolve(premise['source']['path'])).read_text() != apply_edit(Path(resolve(premise['original']['path'])).read_text(), PREMISE_EDIT):
        raise ValueError('premise mutant differs from specified edit')
    diagnosis = ''.join(Path(resolve(premise['commands'][2][key]['path'])).read_text() for key in ('stdout', 'stderr'))
    if 'error:' not in diagnosis or 'depends on Zcash.Validation.Historical.Sigops.ValidScriptReplies' not in diagnosis:
        raise ValueError('whole-Script premise was not diagnosed')
    return list(IDS)
