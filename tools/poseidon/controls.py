#!/usr/bin/env python3
"""Isolate wrong implementations and source associations from the useful positive."""

import argparse
import copy
import json
from pathlib import Path
import subprocess

from lean_artifacts import selected_lake
from poseidon import evidence
from review_transport import digest, load

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
PROFILE = 'Compatible (Nullifier.primitives other)'
PROFILE_POSITIVES = {'constants-shifted': 'key-first', 'wrong-capacity': 'key-first',
                     'scalar-modulus-first': 'at-q-zero', 'wrong-fixed-base': 'above-q',
                     'ignore-commitment-sign': 'cancelling-commitment'}


def change(source, before, after):
    evidence.need(source.count(before) == 1, 'control mutation site changed')
    return source.replace(before, after)


def compiler_outcome(source, log, status, stderr, negative):
    if not negative:
        evidence.need(status == 0 and not stderr and not log, 'unchanged proof positive')
        return {'result': 'elaborated'}
    term = 'poseidonCompatible other'
    lines = source.splitlines()
    position = {'line': len(lines), 'column': lines[-1].index(term)}
    evidence.need(status == 1 and not stderr and len(log) == 1 and log[0]['severity'] == 'error' and
                  log[0]['pos'] == position and log[0]['kind'] == '[anonymous]',
                  'missing-premise compiler rejection did not reach the caller')
    # Check the displayed Lean expression, inferred function type and expected
    # proposition, without selecting the compiler's surrounding English text.
    data = log[0]['data']
    fragments = [' '.join(line.split()) for line in data.splitlines() if line.startswith(' ') and line.strip()]
    evidence.need(fragments == [term, f'{PROFILE} → {PROFILE}', PROFILE] and
                  not any(x in data.lower() for x in ('timeout', 'heartbeat', 'maximum recursion',
                          'unknown module', 'unknown identifier', 'failed to import', 'out of memory')),
                  'not the missing agreement premise type conflict')
    return {'result': 'proof rejection', 'theorem': 'poseidonCompatible', 'line': position['line']}


def compiler_receipt(case, diagnostics, status, stderr, outcome):
    return {'argv': ['lake', 'env', 'lean', '--json', '--root=$CONTROLS', '$CONTROLS/' + case.name],
            'sourceSha256': digest(case), 'diagnosticsSha256': digest(diagnostics),
            'exit': status, 'stderr': stderr, 'outcome': outcome}


def compiler_control(out, label, source):
    case = out / (label + '.lean')
    case.write_text(source)
    compiled = subprocess.run([selected_lake(), 'env', 'lean', '--json', f'--root={out}', case],
                              cwd=LEAN, capture_output=True, text=True, timeout=120)
    rows = [json.loads(line) for line in compiled.stdout.splitlines()]
    log = [{key: row.get(key) for key in ('severity', 'pos', 'data', 'kind')} for row in rows]
    diagnostics = out / (label + '.diagnostics.json')
    evidence.put(diagnostics, log)
    outcome = compiler_outcome(source, log, compiled.returncode, compiled.stderr, label == 'poseidonCompatible')
    evidence.put(out / (label + '.execution.json'),
                 compiler_receipt(case, diagnostics, compiled.returncode, compiled.stderr, outcome))
    return outcome


def compatibility_clients(bridge):
    bridge = bridge.split('/-- The selected Action circuit')[0] + 'end Zcash.Pools.Orchard.Statement.Ironwood\n'
    header = f'theorem poseidonCompatible (other : Primitives) : {PROFILE} :='
    caller = ('\nopen Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard.Statement.Ironwood\n'
              f'example (other : Primitives) : {PROFILE} := poseidonCompatible other\n')
    unagreed = change(bridge, header, f'theorem poseidonCompatible (other : Primitives) (_agree : {PROFILE}) : {PROFILE} :=')
    return bridge + caller, unagreed + caller


def compatibility_diagnostic(source):
    lines = source.splitlines()
    term = 'poseidonCompatible other'
    return {'severity': 'error', 'kind': '[anonymous]',
            'pos': {'line': len(lines), 'column': lines[-1].index(term)},
            'data': f'Type mismatch\n  {term}\nhas type\n  {PROFILE} → {PROFILE}\n'
                    f'but is expected to have type\n  {PROFILE}'}


def proof_sources(arithmetic, bridge):
    closed, unagreed = compatibility_clients(bridge)
    # Only the arity of the changed endpoint and which hypothesis the caller
    # supplies differ. Demonstrate that this same candidate builds with it.
    without, caller = unagreed.rsplit('\nexample ', 1)
    repaired = without + '\nexample ' + caller.replace(
        '(other : Primitives) :', f'(other : Primitives) (agree : {PROFILE}) :').replace(
        ':= poseidonCompatible other', ':= poseidonCompatible other agree')
    return {'unchanged-arithmetic': arithmetic, 'unchanged-bridge': bridge, 'closed-client': closed,
            'explicit-agreement-client': repaired, 'poseidonCompatible': unagreed}


def proof_controls(out):
    arithmetic = (LEAN / 'Zcash/Primitives/Poseidon.lean').read_text()
    bridge = (LEAN / 'Zcash/Pools/Orchard/Statement/Ironwood/Poseidon.lean').read_text()
    return {name: compiler_control(out, name, source) for name, source in proof_sources(arithmetic, bridge).items()}


def swapped_source(arithmetic):
    source = arithmetic.split('@[simp] theorem hash_ironwood')[0]
    source = change(source, 'ofField (Hash.ConstantLength.value #v[toField nk, toField rho])',
                    'ofField (Hash.ConstantLength.value #v[toField rho, toField nk])')
    return (source + 'end Zcash.Primitives.Poseidon\n\n'
            'def main : IO Unit := IO.println (Zcash.Primitives.Poseidon.hash 1 2).val\n')


def swapped_hash(out, evidence_root):
    case = out / 'Swapped.lean'
    case.write_text(swapped_source((LEAN / 'Zcash/Primitives/Poseidon.lean').read_text()))
    run = subprocess.run([selected_lake(), 'env', 'lean', f'--root={out}', '--run', case],
                         cwd=LEAN, capture_output=True, text=True, timeout=120, check=True)
    evidence.need(not run.stderr, 'swapped implementation emitted compiler diagnostics')
    evidence.put(out / 'Swapped.execution.json',
                 {'argv': ['lake', 'env', 'lean', '--root=$CONTROLS', '--run', '$CONTROLS/' + case.name],
                  'sourceSha256': digest(case), 'exit': run.returncode, 'stderr': run.stderr, 'stdout': run.stdout})
    observed = evidence.ref.encode(int(run.stdout.strip()))
    tables = evidence.ref.table(evidence_root / 'poseidonperm_x5_pallas_3.sage')
    want = evidence.ref.encode(evidence.ref.hash_words(1, 2, tables))
    evidence.need(observed == evidence.ref.encode(evidence.ref.hash_words(2, 1, tables)) and observed != want,
                  'swapped implementation was not distinguished')
    return {'result': 'behavioral mismatch', 'original': want, 'swapped': observed}


def profile_controls(observed, probe, reference):
    evidence.need(observed.keys() == PROFILE_POSITIVES.keys(), 'executed altered profile inventory')
    result = {}
    for name, unchanged in PROFILE_POSITIVES.items():
        altered, original = observed[name], probe[unchanged]
        evidence.need(altered == reference[name]['observed'] and original != altered,
                      'altered profile disagrees with reference or unchanged case: ' + name)
        result[name] = {'result': 'behavioral mismatch', 'original': original, 'altered': altered}
    return result


def altered_arithmetic(evidence_root, out):
    source = ROOT / 'tools/poseidon/MutationValues.lean'
    run = subprocess.run([selected_lake(), 'env', 'lean', '--run', source], cwd=LEAN,
                         capture_output=True, text=True, timeout=120, check=True)
    observed = json.loads(run.stdout)
    expected = load(evidence_root / 'controls.json')
    probe = {row['case']: row['value'] for row in load(evidence_root / 'lean-compiled.json')}
    result = profile_controls(observed, probe, expected)
    evidence.need(not run.stderr, 'altered implementation emitted compiler diagnostics')
    evidence.put(out / 'altered-arithmetic.json', observed)
    evidence.put(out / 'MutationValues.execution.json',
                 {'argv': ['lake', 'env', 'lean', '--run', source.relative_to(ROOT).as_posix()],
                  'sourceSha256': digest(source), 'exit': run.returncode, 'stderr': run.stderr,
                  'outputSha256': digest(out / 'altered-arithmetic.json')})
    return result


def source_controls(evidence_root, contexts, openings, results):
    route = evidence.lifecycle.Route(evidence_root)
    original = load(evidence_root / 'lifecycle-slice.json')
    result = {}
    for case, expected in [('wrong-pool', 'candidate original indexed occurrence'),
                           ('wrong-action', 'candidate original indexed occurrence'),
                           ('stale-restore', 'exact funded fork scope')]:
        sliced = copy.deepcopy(original)
        changed = sliced['candidate-424']['actions'][0]
        if case == 'wrong-pool':
            changed['pool'] = 'ironwood'
        elif case == 'wrong-action':
            changed['source']['actionIndex'] = 1
        else:
            sliced['funded-restored']['owner'] = sliced['funded-canonical']['owner']
        try:
            evidence.checked_source(route, sliced, contexts, openings, results)
        except ValueError as rejected:
            evidence.need(expected in str(rejected), 'wrong rejecting boundary: ' + str(rejected))
            result[case] = str(rejected)
        else:
            raise ValueError('source control accepted: ' + case)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('evidence', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir()
    contexts, _, openings = evidence.source_material(args.evidence)
    observations = load(args.evidence / 'sdk-openings.json')
    results = dict(proofs=proof_controls(out), source=source_controls(args.evidence, contexts, openings, observations),
                   implementation=altered_arithmetic(args.evidence, out) |
                   {'swapped-key-input': swapped_hash(out, args.evidence)})
    evidence.put(out / 'controls.json', results)


if __name__ == '__main__':
    main()
