"""Compiled semantic controls; an elaboration or process failure cannot kill a fault."""
import json
import os
from pathlib import Path
import subprocess

from historical_mutation import Edit, isolated_lean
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


def run(root, out, lake):
    out.mkdir()
    prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    lean = Path(prefix) / 'bin/lean'
    launches = []
    source = root / 'lean' / WITNESS
    baseline = {**os.environ, 'LEAN_PATH': str(root / 'lean/.lake/build/lib/lean')}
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
    return dict(baseline=launches, mutants=results)
