"""Compiled semantic controls; an elaboration or process failure cannot kill a fault."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

from historical_mutation import Edit, apply_edit, isolated_lean
from lean_artifacts import module_files, search_path
from note_tree_semantic_mutations import build_overlay
from observations import identity
from qualification import require, run_process

SPEC = 'Zcash/Pools/Transparent/Script/Spec.lean'
EXEC = 'Zcash/Pools/Transparent/Script/Exec.lean'
BLOCK = 'Zcash/Validation/Historical/SigopsExec.lean'
FINAL = 'Zcash/Validation/Historical/Exec.lean'
CONTROL = 'Tests/ScriptSigopsControls.lean'
WITNESS = 'Tests/ScriptSigopsWitness.lean'
# The structural vector has a 22-op coinbase, six two-input spends with
# two identical OP_RETURN outputs each, and a 3-of-N redeem per spend.
WANTED = dict(multi=[34, 52, 40, 7, 1, 0, 0, 0, 0, 0, 1, 1, 22, 0] +
              [n for i in range(1, 7) for n in (i, 2, 2, 2, 3)],
              resource=True, chronology=True, limit=['past-limit', 'past-limit', 'sigops', 'sigops'],
              pushed=0, accurate=3, suffix=1, payload=1, template=False, extracted=None)
# Non-semantic edits of the same production caller must change the sealed
# source identity while leaving the complete executable witness intact.
REFACTORS = {
    'extract-helper': Edit(BLOCK, 'def transaction ',
        '  let spent := previous.toArray\n  let inputs := view.inputs.mapIdx fun i wire =>\n    let script := wire.scriptSig.extract raw\n    let redeem := if ordinal = 0 then none else\n      spent[i]?.bind fun output => p2sh script output.scriptPubKey',
        '  let spent := previous.toArray\n  let lookup := fun (i : Nat) (script : ByteArray) =>\n    spent[i]?.bind fun output => p2sh script output.scriptPubKey\n  let inputs := view.inputs.mapIdx fun i wire =>\n    let script := wire.scriptSig.extract raw\n    let redeem := if ordinal = 0 then none else lookup i script'),
    'comment': Edit(BLOCK, 'def transaction ', 'let spent := previous.toArray',
                    'let spent := previous.toArray -- same resolved coins'),
    'formatting': Edit(BLOCK, 'def transaction ', 'spent[i]?.bind fun output => p2sh script output.scriptPubKey',
                       'spent[i]?.bind fun output =>\n        p2sh script output.scriptPubKey'),
    'private-local': Edit(BLOCK, 'def transaction ', 'let spent := previous.toArray\n  let inputs := view.inputs.mapIdx fun i wire =>\n    let script := wire.scriptSig.extract raw\n    let redeem := if ordinal = 0 then none else\n      spent[i]?.bind fun output => p2sh script output.scriptPubKey',
                          'let resolved := previous.toArray\n  let inputs := view.inputs.mapIdx fun i wire =>\n    let script := wire.scriptSig.extract raw\n    let redeem := if ordinal = 0 then none else\n      resolved[i]?.bind fun output => p2sh script output.scriptPubKey'),
}

# Each mutant must reach the specified observable stage, not just some failure.
MUTANTS = {
    'count-push-data': (Edit(EXEC, 'def countFrom ', 'countFrom mode s fuel ins.stop',
                             'countFrom mode s fuel (pos + 1)'), 'pushed', None, 42),
    'coupled-legacy': (Edit(SPEC, 'def contribution ', 'mode = .accurate ∧ 81 ≤ previous',
                            'mode = .legacy ∧ 81 ≤ previous'), 'accurate', None, 20),
    'discard-prefix': (Edit(EXEC, 'def countFrom ', '| none => total', '| none => 0'), 'suffix', None, 0),
    'small-stack-byte': (Edit(EXEC, 'def p2sh ', 'some ⟨ins.payloadStart, ins.payloadStop,',
                              'some ⟨if ins.opcode = 81 then ins.start else ins.payloadStart, ins.payloadStop,'),
                         'payload', None, 0),
    'weak-template': (Edit(SPEC, 'def IsP2SH ', 's.size = 23', 's.size ≥ 23'), 'template', None, True),
    'wrong-previous': (Edit(BLOCK, 'def transaction ', 'spent[i]?.bind', 'spent[0]?.bind'), 'multi', 1, 34),
    'omit-coinbase': (Edit(BLOCK, 'def transaction ', 'count .legacy script, redeem',
                           'if ordinal = 0 then 0 else count .legacy script, redeem'), 'multi', 0, 13),
    'omit-outputs': (Edit(BLOCK, 'def transaction ', 'previous, inputs, outputs⟩',
                          'previous, inputs, []⟩'), 'multi', 0, 21),
    'drop-input': (Edit(BLOCK, 'def transaction ', '⟨ordinal, previous, inputs, outputs⟩',
                        '⟨ordinal, previous, inputs.dropLast, outputs⟩'), 'multi', None, []),
    'drop-transaction': (Edit(BLOCK, 'def build ', 'then some ⟨rows⟩ else none',
                              'then some ⟨rows.dropLast⟩ else none'), 'multi', 3, 6),
    'redistribute': (Edit(BLOCK, 'def checkRows ', 'receipt.sigops = row.additional',
                          'receipt.sigops ≤ row.additional + 1'), 'multi', 5, 1),
    'foreign-charge': (Edit(BLOCK, 'def checkRows ', 'receipt.sigops = 0', 'receipt.sigops ≤ 1'), 'multi', 6, 1),
    'bypass-limit': (Edit(FINAL, 'def acceptPrepared ', 'require (completion.sigops ≤ Zcash.Types.maxBlockSigops) .sigops',
                          'require true .sigops'), 'limit', 2, 'past-limit'),
}


def check(name, row):
    _, key, index, changed = MUTANTS[name]
    actual = row['actual']
    require(set(actual) == set(WANTED) and row['id'] == name and row['expected'] == WANTED,
            f'{name}: witness shape or reference changed')
    item = actual[key] if index is None else actual[key][index]
    require(actual != WANTED and item == changed and type(item) is type(changed),
            f'{name}: survived or failed at wrong stage: {item}')
    if name == 'weak-template':
        require(actual['extracted'] == 1, 'weak template did not reach coupled extraction')
    require([x['label'] for x in row['launches']][-1] == 'execute' and
            all(x['exitCode'] == 0 and not x['timedOut'] for x in row['launches']), 'not a behavioral kill')


def check_refactors(root, out, rows):
    """Reconsume the exact refactor inventory, source changes and observations."""
    root, out = root.resolve(), out.resolve()
    require(isinstance(rows, list) and [row['id'] for row in rows] == list(REFACTORS),
            'refactor inventory differs')
    for row in rows:
        edit = REFACTORS[row['id']]
        case = out / ('refactor-' + row['id'])
        source = root / 'lean' / edit.path
        before = source.read_text()
        after = apply_edit(before, edit)
        digest = lambda text: hashlib.sha256(text.encode()).hexdigest()
        require(row['changes'] == [dict(path='lean/' + edit.path, before=digest(before), after=digest(after))]
                and row['baselineLeanSha256'] != row['mutantLeanSha256'], 'wrong refactor source change')
        require(row['witness'] == identity(root / 'lean' / WITNESS), 'wrong refactor witness')
        for field in ('compiler', 'witness', 'patch', 'module'):
            require(identity(Path(row[field]['path'])) == row[field], 'changed refactor dependency: ' + field)
        require(Path(row['patch']['path']) == case / 'mutation.diff'
                and Path(row['module']['path']) == case / Path(edit.path).with_suffix('.olean').name,
                'refactor evidence escaped its case')
        compiled = case / 'compiled'
        files = sorted(path for path in compiled.rglob('*') if path.is_file())
        require(files and all(not path.is_symlink() for path in files)
                and [identity(path) for path in files] == row['compiledArtifacts'],
                'refactor compiled artifacts changed')
        selected = compiled / Path(edit.path).with_suffix('.olean')
        for suffix, path in module_files(selected).items():
            require(path in files and identity(path)['sha256'] ==
                    identity(case / (selected.stem + suffix))['sha256'],
                    'missing or substituted refactor module companion')
        launches = row['launches']
        require(launches and launches[-1]['label'] == 'execute'
                and all(launch['exitCode'] == 0 and not launch['timedOut'] for launch in launches),
                'refactor did not execute successfully')
        overlay = Path(row['leanPath'])
        sandbox = overlay.parents[3]
        require(overlay == sandbox / '.lake/build/lib/lean', 'wrong refactor overlay')
        label = 'compile-' + Path(edit.path).with_suffix('').as_posix().replace('/', '-')
        compile_rows = [launch for launch in launches if launch['label'] == label]
        require(len(compile_rows) == 1, 'refactor module was not compiled')
        command = compile_rows[0]['command']
        require(Path(command[0]).resolve() == Path(row['compiler']['path'])
                and f'--root={sandbox}' in command and '-o' in command
                and command[command.index('-o') + 1] == str(overlay / Path(edit.path).with_suffix('.olean'))
                and str(sandbox / edit.path) in command, 'wrong refactor compilation')
        command = launches[-1]['command']
        require(Path(command[0]).resolve() == Path(row['compiler']['path'])
                and command[1:] == ['--run', str(sandbox / WITNESS)], 'wrong refactor execution')
        for launch in launches:
            for field in ('stdout', 'stderr'):
                require(Path(launch[field]['path']).parent == case
                        and identity(Path(launch[field]['path'])) == launch[field], 'changed refactor launch')
        require(row['actual'] == WANTED
                and json.loads(Path(launches[-1]['stdout']['path']).read_bytes()) == WANTED,
                'refactor observation changed')


def run(root, out, lake):
    out.mkdir()
    prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    lean = Path(prefix) / 'bin/lean'
    launches = []
    source = root / 'lean' / WITNESS
    baseline = {**os.environ, 'LEAN_PATH': search_path(root / 'lean', root / 'lean/.lake/build/lib/lean')}
    _, stdout, _ = run_process(root / 'lean', out, 'original', [str(lean), '--run', str(source)],
                               launches, timeout=30, env=baseline)
    require(json.loads(Path(stdout).read_text()) == WANTED, 'unchanged structural or completion witness disagrees')
    results = []
    for name, (edit, *_) in MUTANTS.items():
        case = out / name
        case.mkdir()
        row = dict(id=name, expected=WANTED, compiler=identity(lean), witness=identity(source), launches=[])
        with isolated_lean(root, case, (edit,), row) as sandbox:
            rebuild = {SPEC: [EXEC, BLOCK, CONTROL], EXEC: [BLOCK, CONTROL], BLOCK: [CONTROL], FINAL: [CONTROL]}
            env, row['module'] = build_overlay(root, sandbox, case, edit, lean, row['launches'],
                                               *rebuild[edit.path], consumer=WITNESS)
            _, stdout, _ = run_process(sandbox, case, 'execute', [str(lean), '--run', str(sandbox / WITNESS)],
                                       row['launches'], timeout=30, env=env)
            row['actual'] = json.loads(Path(stdout).read_text())
            check(name, row)
            results.append(row)
    refactors = []
    for name, edit in REFACTORS.items():
        case = out / ('refactor-' + name)
        case.mkdir()
        row = dict(id=name, compiler=identity(lean), witness=identity(source), launches=[])
        with isolated_lean(root, case, (edit,), row) as sandbox:
            env, row['module'] = build_overlay(root, sandbox, case, edit, lean, row['launches'],
                                               CONTROL, consumer=WITNESS)
            row['leanPath'] = env['LEAN_PATH']
            _, stdout, _ = run_process(sandbox, case, 'execute', [str(lean), '--run', str(sandbox / WITNESS)],
                                       row['launches'], timeout=30, env=env)
            row['actual'] = json.loads(Path(stdout).read_text())
            require(row['actual'] == WANTED and row['baselineLeanSha256'] != row['mutantLeanSha256'],
                    f'{name}: refactor changed the caller observation or did not change source identity')
            row['compiledArtifacts'] = [identity(path) for path in sorted((case / 'compiled').rglob('*'))
                                        if path.is_file()]
            refactors.append(row)
    check_refactors(root, out, refactors)
    return dict(baseline=launches, mutants=results, refactors=refactors)
