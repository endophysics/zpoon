"""Isolated Lean mutations. Count only the intended change with a surviving positive."""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path

from observations import identity
import v7_reference as ref


@dataclass(frozen=True)
class Fault:
    name: str
    witness: str
    control: str
    edits: tuple[tuple[str, str, str], ...]


ZERO_WRITER = ('Writer', 'I64InRange e.body ∧ e.body ≠ 0', 'I64InRange e.body')
FAULTS = (
    Fault('nonstrict', 'duplicate-effect', 'numeric-order', (
        ('Maps', 'x.typeId < y.typeId && checkOrdered', 'x.typeId ≤ y.typeId && checkOrdered'),)),
    Fault('pair-order', 'duplicate-variant', 'numeric-order', (
        ('Maps', 'x.typeId < y.typeId && checkOrdered',
         '(x.typeId < y.typeId || (x.typeId == y.typeId && x.variant < y.variant)) && checkOrdered'),)),
    Fault('omit-agreement', 'variant-mismatch', 'sparse', (
        ('Maps', 'checkAgree ds es && checkCovered', 'checkCovered'),)),
    Fault('omit-coverage', 'orphan', 'sparse', (
        ('Maps', 'checkAgree ds es && checkCovered auth es', 'checkAgree ds es'),)),
    Fault('ordinal-match', 'sparse', 'opaque', (
        ('Maps', 'checkCovered auth es', 'auth == es.take auth.length'),)),
    Fault('narrow-id', 'widths', 'sparse', (
        ('Exec', '⟨⟨t, variant⟩, body⟩', '⟨⟨t % 9223372036854775808, variant⟩, body⟩'),)),
    Fault('outer-limit', 'effect-only', 'delta-only', (
        ('Payload', 'l.item.body.start, l.item.body.stop⟩', 'l.item.body.start, v.cursor.limit⟩'),)),
    Fault('missing-auth', 'missing-auth', 'sparse', (
        ('Exec', 'let (auth, n) ← readMap', 'let (auth, n) ← if e.remaining = 0 then .ok ([], e) else readMap'),)),
    Fault('ignore-trailing', 'exact-suffix', 'sparse', (
        ('Exec', 'if n.position = c.limit then', 'if n.position ≤ c.limit then'),)),
    Fault('five-words', 'five-word', 'write-valid', (
        ('Exec', 'let (expiry, n) ← (readLE 4 d).mapError (fieldError d)',
         'let (_, extra) ← (readLE 4 d).mapError (fieldError d)\n'
         '    let (expiry, n) ← (readLE 4 extra).mapError (fieldError extra)'),)),
    Fault('write-zero', 'write-zero', 'write-valid', (ZERO_WRITER,)),
    # Re-elaborate the real prefix/exact equivalences against this weaker source.
    # A proof of equivalence alone cannot distinguish the altered grammar.
    Fault('coupled-zero', 'delta-zero', 'delta-only', (
        ('Spec', 'l.item.body ≠ 0', 'I64InRange l.item.body'),
        ('Exec', 'l.item.body ≠ 0', 'I64InRange l.item.body'), ZERO_WRITER)),
)


def plan(faults):
    return [{'fault': f.name, 'witness': f.witness, 'preserved': f.control, 'kind': 'behavioral-kill'}
            for f in faults]


def verify_selection(expected, selected, stage):
    def by_fault(rows):
        return {r['fault']: r for r in rows}

    required = by_fault(expected)
    if not required or len(required) != len(expected):
        raise ValueError('empty or duplicate required mutation')
    if len(selected) != len(required) or by_fault(selected) != required:
        raise ValueError(f'{stage} mutation inventory mismatch')


def verify_outcomes(expected, planned, outcomes, checked):
    verify_selection(expected, planned, 'planned')
    executed = [{k: row[k] for k in ('fault', 'witness', 'preserved', 'kind')} for row in outcomes]
    verify_selection(expected, executed, 'executed')
    rows = {r['id']: r for r in checked}
    for row in outcomes:
        name = row['fault']
        if row.get('decoderEquivalencesElaborated') is not (name == 'coupled-zero'):
            raise ValueError(f'{name}: decoder equivalence elaboration mismatch')
        if not intended(name, rows[row['witness']], row['response']):
            raise ValueError(f'{name}: survivor or wrong-stage difference')
        if not ref.compare(rows[row['preserved']]['expected'], row['controlResponse']):
            raise ValueError(f'{name}: lost control')
    return {'expected': expected, 'planned': planned, 'executed': executed}


def assemble(parts, fault=None):
    """Use actual module bodies in a fresh compilation unit, never patch the checkout."""
    sources = parts.copy()
    if fault:
        for module, before, after in fault.edits:
            if sources[module].count(before) != 1:
                raise ValueError(f'{fault.name}: invalid mutant anchor: {module}')
            sources[module] = sources[module].replace(before, after)
    modules = ['Spec', 'Maps', 'Exec', 'Writer', 'Layout', 'Payload', 'Probe']
    if fault is None or fault.name == 'coupled-zero':
        modules += ['Basics', 'MapProofs', 'Proofs']
    imports, bodies = set(), []
    for module in modules:
        for line in sources[module].splitlines():
            if line.startswith('import '):
                if not line.startswith('import Zcash.Transaction.V7.Envelope.'):
                    imports.add(line)
            else:
                bodies.append(line)
    if fault is None or fault.name == 'coupled-zero':
        bodies += ['open Zcash.Transaction.V7.Envelope',
                   'example := decodePrefixWithBudget_iff', 'example := decodeExactWithBudget_iff',
                   'example := decodeCheckedWithBudget_iff']
    return '\n'.join([*sorted(imports), *bodies, ''])


def intended(name, row, actual):
    request, expected = row['request'], row['expected']
    if ref.compare(expected, actual):
        return False
    if name == 'ordinal-match':
        return (actual.get('error'), actual.get('position')) == ('nonCanonical', expected['stop'])
    if name == 'write-zero':
        return actual.get('encoded') == request['leading'] + '0700008020a387875b16a53700000000010100' + '00' * 10
    if 'value' not in actual or 'error' in actual:
        return False
    if name == 'outer-limit':
        scope = actual['maps'][1]['records'][0]['scope']
        return scope['limit'] == request['limit'] and not scope['exact'] and actual['value'] == expected['value']
    if name == 'narrow-id':
        return actual['value']['effects'][-1][0] == str(2**63 - 1) and actual['stop'] == expected['stop']
    if name == 'ignore-trailing':
        return actual['stop'] == '19' and actual['reconstructed'] == request['bytes'][:-2]
    if name == 'missing-auth':
        return actual['stop'] == '18' and actual['reconstructed'] == request['bytes'] + '00'
    if name == 'five-words':
        return actual['stop'] == '23' and actual['effectEnd'] == '22'
    return actual['stop'] == request['limit'] and actual['reconstructed'] == request['bytes']


def run(root: Path, output: Path, checked, cases, artifacts, *, required, lake):
    from qualification import run_process
    faults = FAULTS
    planned = plan(faults)
    verify_selection(required, planned, 'planned')
    owner = root / 'lean/Zcash/Transaction/V7/Envelope'
    modules = ('Spec', 'Maps', 'Exec', 'Writer', 'Layout', 'Payload', 'Basics', 'MapProofs', 'Proofs')
    parts = {m: (owner / f'{m}.lean').read_text() for m in modules}
    parts['Probe'] = (root / 'lean/Zcash/Runtime/WireV7/Probe.lean').read_text()
    rows = {row['id']: row for row in checked}
    outcomes = []
    ids = sorted({case for f in faults for case in (f.control, f.witness)})
    for fault in (None, *faults):
        label = 'baseline' if fault is None else fault.name
        selected = ids if fault is None else [fault.control, fault.witness]
        unit = output / f'{label}.lean'
        unit.write_text(assemble(parts, fault), encoding='utf-8')
        requests = output / f'{label}.jsonl'
        requests.write_text(''.join(json.dumps(rows[k]['request']) + '\n' for k in selected))
        artifacts.append(identity(unit))
        _, stdout, code = run_process(root / 'lean', output, 'mutation-' + label,
                                      [lake, 'env', 'lean', '--run', str(unit)], cases,
                                      timeout=30, check=False, stdin=requests)
        if code:
            raise ValueError(f'{label}: invalid mutant or execution failure, not a kill; see {stdout}')
        replies = [json.loads(line) for line in Path(stdout).read_text().splitlines()]
        if len(replies) != len(selected):
            raise ValueError(f'{label}: incomplete mutation execution')
        for key, actual in zip(selected, replies, strict=True):
            if fault and key == fault.witness:
                if not intended(label, rows[key], actual):
                    raise ValueError(f'{label}: survivor or wrong-stage difference on {key}')
            elif (fault and 'error' in rows[key]['expected']) or not ref.compare(rows[key]['expected'], actual):
                raise ValueError(f'{label}: lost control {key}')
        if fault:
            outcomes.append({'fault': label, 'kind': 'behavioral-kill', 'witness': fault.witness,
                             'preserved': fault.control, 'controlResponse': replies[0], 'response': replies[-1],
                             'decoderEquivalencesElaborated': label == 'coupled-zero'})
    return planned, outcomes
