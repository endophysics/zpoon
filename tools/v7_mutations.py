"""Isolated Lean mutations. Count only the intended change with a surviving positive."""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path

from observations import identity
import v7_reference as ref
import v7_mutation_audit as proof


@dataclass(frozen=True)
class Fault:
    name: str
    witness: str
    control: str
    edits: tuple[tuple[str, str, str], ...]
    companions: tuple[str, ...] = ()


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


def verify_outcomes(expected, planned, outcomes, checked, *, context):
    return verify_suite(expected, planned, outcomes, checked, context, FAULTS, sources(),
                        assemble, intended, '')


def verify_suite(expected, planned, outcomes, checked, context, faults, parts, compile_unit, distinguish, prefix):
    verify_selection(expected, plan(faults), 'required')
    verify_selection(expected, planned, 'planned')
    executed = [{k: row[k] for k in ('fault', 'witness', 'preserved', 'kind')} for row in outcomes]
    verify_selection(expected, executed, 'executed')
    rows = {r['id']: r for r in checked}
    by_name = {f.name: f for f in faults}
    for row in outcomes:
        name = row['fault']
        label = prefix + name
        fault = by_name[name]
        if 'invocation' in row or 'elaboration' in row:
            raise ValueError(f'{label}: duplicate execution evidence')
        if not distinguish(name, rows[row['witness']], row['response']):
            raise ValueError(f'{name}: survivor or wrong-stage difference')
        control = rows[row['preserved']]['expected']
        if 'error' in control or not ref.compare(control, row['controlResponse']):
            raise ValueError(f'{name}: lost control')
        companions = row.get('companions', {})
        if set(companions) != set(fault.companions):
            raise ValueError(f'{label}: missing or substituted companion')
        for key in fault.companions:
            if not distinguish(name, rows[key], companions[key]):
                raise ValueError(f'{label}: wrong companion outcome for {key}')
        ids = [fault.control, fault.witness, *fault.companions]
        requests = [rows[k]['request'] for k in ids]
        replies = [row['controlResponse'], row['response'], *(companions[k] for k in fault.companions)]
        elaborated = context.check(label, row.get('execution'), compile_unit(parts, fault), ids, requests, replies)
        if label in proof.OMISSIONS:
            reject_omission(context, label, row.get('omission'), compile_unit(parts, fault, prove=False),
                            ids, requests, replies)
        if row.get('decoderEquivalencesElaborated') is not elaborated:
            raise ValueError(f'{name}: decoder equivalence elaboration mismatch')
    return {'expected': expected, 'planned': planned, 'executed': executed}


def reject_omission(context, label, evidence, body, ids, requests, replies):
    # All launches, source identities and replies must still check. Only an
    # actual missing local theorem inventory is a successful omission control.
    try:
        context.check(label, evidence, body, ids, requests, replies, omission=True)
    except ValueError as error:
        if str(error) == f'{label}: missing or substituted local equivalences':
            return
        raise
    raise ValueError(f'{label}: proof-less experiment credited')


def assemble(parts, fault=None, *, prove=None):
    """Use actual module bodies in a fresh compilation unit, never patch the checkout."""
    if prove is None:
        prove = fault is None or fault.name == 'coupled-zero'
    sources = parts.copy()
    if fault:
        for module, before, after in fault.edits:
            if sources[module].count(before) != 1:
                raise ValueError(f'{fault.name}: invalid mutant anchor: {module}')
            sources[module] = sources[module].replace(before, after)
    modules = ['Spec', 'Maps', 'Exec', 'Writer', 'Layout', 'Payload', 'Probe']
    if prove:
        modules += ['Basics', 'MapProofs', 'Proofs']
    imports, bodies = set(), []
    for module in modules:
        for line in sources[module].splitlines():
            if line.startswith('import '):
                if not line.startswith('import Zcash.Transaction.V7.Envelope.'):
                    imports.add(line)
            else:
                bodies.append(line)
    if prove:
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


def sources():
    root = proof.ROOT
    owner = root / 'lean/Zcash/Transaction/V7/Envelope'
    modules = ('Spec', 'Maps', 'Exec', 'Writer', 'Layout', 'Payload', 'Basics', 'MapProofs', 'Proofs')
    parts = {m: (owner / f'{m}.lean').read_text() for m in modules}
    parts['Probe'] = (root / 'lean/Zcash/Runtime/WireV7/Probe.lean').read_text()
    return parts


def run(context, checked, cases, artifacts, *, required):
    planned, challenges, _ = execute(context, checked, cases, artifacts, required, FAULTS, sources(),
                                     assemble, intended, '')
    return planned, challenges


def launch(context, cases, artifacts, label, body, ids, requests, *, omission=False):
    from qualification import run_process
    directory = context.directory
    if omission:
        directory = directory / 'proof-omission'
        directory.mkdir(exist_ok=True)
    unit = directory / f'{label}.lean'
    unit.write_text(proof.instrument(directory, label, body), encoding='utf-8')
    source = identity(unit)
    artifacts.append(source)
    inputs = directory / f'{label}.jsonl'
    inputs.write_text(''.join(json.dumps(request) + '\n' for request in requests))
    cwd = proof.ROOT / 'lean'
    _, stdout, code = run_process(cwd, directory, 'mutation-' + label,
                                  [context.lake, 'env', 'lean', '--run', str(unit)], cases,
                                  timeout=60, check=False, stdin=inputs)
    invocation = cases[-1]
    invocation['cwd'] = str(cwd)
    invocation['experimentSha256'] = context.experiment(source, ids)
    if code:
        raise ValueError(f'{label}: invalid mutant or execution failure, not a kill; see {stdout}')
    if source != identity(unit):
        raise ValueError(f'{label}: compilation source changed during execution')
    with Path(stdout).open() as stream:
        replies = [json.loads(line) for line in stream]
    if len(replies) != len(requests):
        raise ValueError(f'{label}: incomplete mutation execution')
    evidence = {'unit': source, 'invocation': invocation, 'caseIds': ids}
    if label in proof.REQUIRED:
        evidence['audit'] = identity(directory / f'{label}.audit.json')
        artifacts.append(evidence['audit'])
    return replies, evidence


def execute(context, checked, cases, artifacts, required, faults, parts, compile_unit, distinguish, prefix):
    planned = plan(faults)
    verify_selection(required, planned, 'planned')
    rows = {row['id']: row for row in checked}
    outcomes = []
    ids = sorted({case for f in faults for case in (f.control, f.witness, *f.companions)})
    for fault in (None, *faults):
        label = prefix + ('baseline' if fault is None else fault.name)
        selected = ids if fault is None else [fault.control, fault.witness, *fault.companions]
        requests = [rows[k]['request'] for k in selected]
        body = compile_unit(parts, fault)
        replies, evidence = launch(context, cases, artifacts, label, body, selected, requests)
        elaborated = context.check(label, evidence, body, selected, requests, replies)
        for key, actual in zip(selected, replies, strict=True):
            if fault and key != fault.control:
                if not distinguish(fault.name, rows[key], actual):
                    raise ValueError(f'{label}: survivor or wrong-stage difference on {key}')
            elif (fault and 'error' in rows[key]['expected']) or not ref.compare(rows[key]['expected'], actual):
                raise ValueError(f'{label}: lost control {key}')
        if fault:
            row = {'fault': fault.name, 'kind': 'behavioral-kill', 'witness': fault.witness,
                   'preserved': fault.control, 'controlResponse': replies[0], 'response': replies[1],
                   'decoderEquivalencesElaborated': elaborated, 'execution': evidence}
            if fault.companions:
                row['companions'] = dict(zip(fault.companions, replies[2:], strict=True))
            if label in proof.OMISSIONS:
                omitted = compile_unit(parts, fault, prove=False)
                _, row['omission'] = launch(context, cases, artifacts, label, omitted, selected, requests, omission=True)
                reject_omission(context, label, row['omission'], omitted, selected, requests, replies)
            outcomes.append(row)
        else:
            baseline = evidence
    return planned, outcomes, baseline
