#!/usr/bin/env python3
"""Isolate wrong implementations and source associations from the useful positive."""

import argparse
import copy
import json
from pathlib import Path
import subprocess

from lean_artifacts import selected_lake
from poseidon import evidence
from review_transport import load

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
PROFILE = 'Compatible (Nullifier.primitives other)'
PROFILE_POSITIVES = {'constants-shifted': 'key-first', 'wrong-capacity': 'key-first',
                     'scalar-modulus-first': 'at-q-zero', 'wrong-fixed-base': 'above-q',
                     'ignore-commitment-sign': 'cancelling-commitment'}


def change(source, before, after):
    evidence.need(source.count(before) == 1, 'control mutation site changed')
    return source.replace(before, after)


def compiler_control(out, label, source, expected=None):
    case = out / (label + '.lean')
    case.write_text(source)
    compiled = subprocess.run([selected_lake(), 'env', 'lean', '--json', f'--root={out}', case],
                              cwd=LEAN, capture_output=True, text=True, timeout=120)
    rows = [json.loads(line) for line in compiled.stdout.splitlines()]
    log = [{key: row.get(key) for key in ('severity', 'pos', 'data', 'kind')} for row in rows]
    evidence.put(out / (label + '.diagnostics.json'), log)
    errors = [row for row in log if row['severity'] == 'error']
    if expected is None:
        evidence.need(compiled.returncode == 0 and not errors, 'unchanged proof positive')
        return {'result': 'elaborated'}
    evidence.need(compiled.returncode != 0 and errors, 'incorrect implementation unexpectedly proved')
    first = errors[0]
    evidence.need(compiled.returncode == 1 and len(errors) == 1 and not compiled.stderr and
                  first['pos'] == expected and first['kind'] == '[anonymous]' and
                  not any(x in first['data'].lower() for x in
                          ('timeout', 'unknown module', 'maximum recursion', 'unknown identifier', 'heartbeat')),
                  'unexpected failure outside the premise-use expression: ' + first['data'])
    return {'result': 'proof rejection', 'theorem': label, 'line': first['pos']['line']}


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


def proof_controls(out):
    arithmetic = (LEAN / 'Zcash/Primitives/Poseidon.lean').read_text()
    bridge = (LEAN / 'Zcash/Pools/Orchard/Statement/Ironwood/Poseidon.lean').read_text()
    normal = compiler_control(out, 'unchanged-arithmetic', arithmetic)
    normal_bridge = compiler_control(out, 'unchanged-bridge', bridge)
    closed, unagreed = compatibility_clients(bridge)
    positive = compiler_control(out, 'closed-client', closed)
    # Only the arity of the changed endpoint and which hypothesis the caller
    # supplies differ. Demonstrate that this same candidate builds with it.
    without, caller = unagreed.rsplit('\nexample ', 1)
    repaired = without + '\nexample ' + caller.replace(
        '(other : Primitives) :', f'(other : Primitives) (agree : {PROFILE}) :').replace(
        ':= poseidonCompatible other', ':= poseidonCompatible other agree')
    supplied = compiler_control(out, 'explicit-agreement-client', repaired)
    line = unagreed.splitlines()[-1]
    position = {'line': len(unagreed.splitlines()), 'column': line.index('poseidonCompatible other')}
    compatibility = compiler_control(out, 'poseidonCompatible', unagreed, position)
    return {'arithmetic': normal, 'bridge': normal_bridge, 'closed-client': positive,
            'explicit-agreement-client': supplied, 'reintroduced-agreement-premise': compatibility}


def swapped_hash(out, evidence_root):
    source = (LEAN / 'Zcash/Primitives/Poseidon.lean').read_text().split('@[simp] theorem hash_ironwood')[0]
    source = change(source, 'ofField (Hash.ConstantLength.value #v[toField nk, toField rho])',
                    'ofField (Hash.ConstantLength.value #v[toField rho, toField nk])')
    case = out / 'Swapped.lean'
    case.write_text(source + 'end Zcash.Primitives.Poseidon\n\n'
                    'def main : IO Unit := IO.println (Zcash.Primitives.Poseidon.hash 1 2).val\n')
    run = subprocess.run([selected_lake(), 'env', 'lean', f'--root={out}', '--run', case],
                         cwd=LEAN, capture_output=True, text=True, timeout=120, check=True)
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
    evidence.put(out / 'altered-arithmetic.json', observed)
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
