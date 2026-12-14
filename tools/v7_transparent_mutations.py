"""Isolated transparent codec faults with independent field-level witnesses."""
from __future__ import annotations

import v7_mutations as shared
from v7_mutations import Fault
from v7_reference import compare

COUPLED = 'coupled-metadata'
_METADATA = '0 < size ∧ (first = some 0 → size = 1)'
_WEAK_METADATA = '0 < size ∧ (first = some 0 → 1 ≤ size)'
FAULTS = (
    Fault('skip-pq-lists', 'pq-out', 'legacy-out', (
        ('Exec', 'let (pOuts, f) ← readCounted 42', 'let (_, f) ← readCounted 42'),
        ('Exec', 'return (⟨ins, outs, pIns, pOuts, lock⟩, n)',
         'return (⟨ins, outs, [], [], lock⟩, n)'),)),
    Fault('optional-pq-counts', 'missing-pq-counts', 'legacy-out', (
        ('Exec', 'let (pIns, d) ← readCounted 40 left readInput b',
         'let (pIns, d) ← if b.remaining = 0 then .ok ([], b) else readCounted 40 left readInput b'),
        ('Exec', 'let (pOuts, f) ← readCounted 42 (left - pIns.length) readPQ d',
         'let (pOuts, f) ← if d.remaining = 0 then .ok ([], d) else readCounted 42 (left - pIns.length) readPQ d'))),
    Fault('legacy-lock-only', 'pq-in', 'legacy-out', (
        ('Exec', 'readLock (ins.length + pIns.length) f', 'readLock ins.length f'),)),
    Fault('auth-tail', 'trailing-auth', 'legacy-in', (
        ('Exec', 'Shielded.readExact (readAuth legacy pq) c', '(readAuth legacy pq c).map Prod.fst'),)),
    Fault('lost-metadata', 'unknown-info', 'legacy-in', (
        ('Sites', 'def Site.associatedData (s : Site) : Span := s.record.associatedData',
         'def Site.associatedData (s : Site) : Span := ⟨s.record.info.start + 1, s.record.info.start + 1⟩'),)),
    Fault('coerce-variant', 'unknown-info', 'legacy-in', (
        ('Sites', 's.record.variant s.owner.envelope.cursor.bytes',
         '(s.record.variant s.owner.envelope.cursor.bytes).map (fun _ => (0 : UInt8))'),)),
    Fault('fixed-signature', 'legacy-in', 'legacy-out', (
        ('Exec', 'if Metadata r.info.length (r.variant c.bytes) then .ok (r, n) else .error .nonCanonical',
         'if Metadata r.info.length (r.variant c.bytes) ∧ r.scriptSig.length = 64 then .ok (r, n) else .error .nonCanonical'),)),
    Fault('pq-as-script', 'pq-out', 'legacy-out', (
        ('Probe', '''("kind", toJson "pq"), ("index", dec u.index), ("ordinal", dec u.ordinal),
      ("span", span ⟨p,p+42⟩), ("value", signedField b x.data.value ⟨p,p+8⟩),
      ("format", numberField b x.data.format.toNat ⟨p+8,p+9⟩),
      ("scheme", numberField b x.data.scheme.toNat ⟨p+9,p+10⟩),
      ("commitment", hashField (p+10) x.data.commitment)''',
         '''("kind", toJson "legacy"), ("index", dec u.index), ("ordinal", dec u.ordinal),
      ("span", span ⟨p,p+42⟩), ("value", signedField b x.data.value ⟨p,p+8⟩),
      ("scriptLength", field b ⟨p+42,p+42⟩), ("scriptPubKey", field b ⟨p+42,p+42⟩)'''),)),
    Fault('omit-pq-offset', 'mixed', 'pq-out', (
        ('Sites', 'x.body.effects.outputs.length + i', 'i'),)),
    Fault('filtered-renumber', 'mixed', 'pq-out', (
        ('Sites', 'x.body.effects.outputs.length + i',
         '(x.body.effects.outputs.filter (fun o => byteAt x.owner.effectCursor.bytes o.scriptPubKey.start != some 0x6a)).length + i'),)),
    Fault('unsigned-value', 'negative', 'legacy-out', (
        ('Probe', 'toJson [signed n, field b s]', 'toJson [dec (n % (2^64)).toNat, field b s]'),)),
    Fault('wrong-occurrence', 'all-pools', 'legacy-out', (
        ('Projection', 'match j.effect with',
         'match (if (v.join 2).effect.isSome then (v.join 2).effect else j.effect) with'),)),
    Fault('effect-prefix', 'trailing-effect', 'legacy-out', (
        ('Exec', 'Shielded.readExact (readEffects cap) effect', '(readEffects cap effect).map Prod.fst'),)),
    Fault(COUPLED, 'zero-extra', 'legacy-in', (('Spec', _METADATA, _WEAK_METADATA),)),
)


def sources():
    root = shared.proof.ROOT
    owner = root / 'lean/Zcash/Transaction/V7/Transparent'
    modules = ('Spec', 'Exec', 'Writer', 'ProjectionSpec', 'Projection', 'Assembly', 'Sites', 'ReaderProofs')
    result = {name: (owner / f'{name}.lean').read_text() for name in modules}
    result['Probe'] = (root / 'lean/Zcash/Runtime/WireV7/TransparentProbe.lean').read_text()
    return result


def assemble(parts, fault=None, *, prove=None):
    texts = parts.copy()
    if fault:
        for module, before, after in fault.edits:
            if texts[module].count(before) != 1:
                raise ValueError(f'{fault.name}: invalid mutant anchor: {module}')
            texts[module] = texts[module].replace(before, after)
    if prove is None:
        prove = fault is None or fault.name == COUPLED
    modules = ['Spec', 'Exec', 'Writer', 'ProjectionSpec', 'Projection', 'Assembly', 'Sites']
    if prove:
        modules += ['ReaderProofs']
    modules += ['Probe']
    imports, body = set(), []
    for module in modules:
        for line in texts[module].splitlines():
            if line.startswith('import '):
                if not line.startswith('import Zcash.Transaction.V7.Transparent.'):
                    imports.add(line)
            else:
                body.append(line)
    if prove:
        body.extend(['open Zcash.Transaction.V7.Transparent', 'example := decode_iff'])
    return '\n'.join([*sorted(imports), *body, ''])


def intended(name, row, actual):
    expected = row['expected']
    if compare(expected, actual):
        return False
    errors = {'skip-pq-lists': ('shape', 'empty'), 'legacy-lock-only': ('effect', 'trailingBytes'),
              'fixed-signature': ('auth', 'nonCanonical')}
    if name in errors:
        stage, error = errors[name]
        return compare(actual, {'stage': stage, 'error': error})
    if name == 'wrong-occurrence':
        return actual.get('stage') == 'effect' and actual.get('error') in ('truncated', 'nonCanonical', 'trailingBytes')
    if actual.get('stop') != row['request']['limit'] or actual.get('transparent', {}).get('status') != 'projected':
        return False
    t = actual['transparent']
    if name in ('optional-pq-counts', 'auth-tail', 'effect-prefix', COUPLED):
        if name == COUPLED:
            return t['inputs'][0]['auth']['info'][2] == '0001'
        if name == 'auth-tail':
            return int(t['auth'][3][1]) == int(t['inputs'][0]['auth']['span'][1]) + 1
        if name == 'effect-prefix':
            return int(t['effect'][3][1]) == int(t['outputs'][-1]['span'][1]) + 3
        return all(int(field[0]) >= int(t['effect'][3][1]) for field in t['counts'][2:])
    e = expected['transparent']
    if name == 'lost-metadata':
        return t['inputs'][0]['auth']['associatedData'][2] == '' and e['inputs'][0]['auth']['associatedData'][2] != ''
    if name == 'coerce-variant':
        return t['inputs'][0]['auth']['variant'] == '0' and e['inputs'][0]['auth']['variant'] != '0'
    if name == 'pq-as-script':
        return (t['outputs'][0]['kind'] == 'legacy' and e['outputs'][0]['kind'] == 'pq' and
                t['outputs'][0]['scriptPubKey'][2] == '' and 'commitment' not in t['outputs'][0])
    if name in ('omit-pq-offset', 'filtered-renumber'):
        actual_pq = [o for o in t['outputs'] if o['kind'] == 'pq']
        expected_pq = [o for o in e['outputs'] if o['kind'] == 'pq']
        offset = 0 if name == 'omit-pq-offset' else sum(not o['scriptPubKey'][2].startswith('6a') for o in e['outputs'] if o['kind'] == 'legacy')
        return bool(actual_pq) and all(int(o['ordinal']) == offset + int(o['index']) for o in actual_pq) and actual_pq != expected_pq
    if name == 'unsigned-value':
        a, b = t['outputs'][0]['value'], e['outputs'][0]['value']
        return int(b[0]) < 0 and int(a[0]) == int(b[0]) % (2**64) and a[1] == b[1]
    return False


def verify(required, planned, outcomes, checked, *, context):
    return shared.verify_suite(required, planned, outcomes, checked, context, FAULTS, sources(), assemble, intended, 'transparent-')


def run(context, checked, cases, artifacts, required):
    planned, outcomes, _ = shared.execute(context, checked, cases, artifacts, required, FAULTS,
                                           sources(), assemble, intended, 'transparent-')
    return verify(required, planned, outcomes, checked, context=context), outcomes


# This source-only experiment evaluates the source predicate itself, independently
# of parsing and without compiling the reader proofs against a deliberately false law.
_SOURCE_IDS = ['metadata-control', 'metadata-zero-associated']
_SOURCE_REQUESTS = [{'size': '1', 'first': '0'}, {'size': '2', 'first': '0'}]
_SOURCE_EXPECTED = {'baseline': [{'value': True}, {'value': False}],
                    'mutant': [{'value': True}, {'value': True}]}


def source_unit(mutant):
    spec = (shared.proof.ROOT / 'lean/Zcash/Transaction/V7/Transparent/Spec.lean').read_text()
    if mutant:
        if spec.count(_METADATA) != 1:
            raise ValueError('source metadata anchor changed')
        spec = spec.replace(_METADATA, _WEAK_METADATA)
    return 'import Zcash.Runtime.WireV7.Transport\n' + spec + '''
open Lean Zcash.Transaction.V7.Transparent Zcash.Runtime.WireV7.Transport
def main : IO Unit := runBatch fun request => do
  let size ← fieldNat request "size"
  let first ← fieldNat request "first"
  if first > 255 then throw "variant out of range"
  return Json.mkObj [("value", toJson (decide (Metadata size (some (UInt8.ofNat first)))))]
'''


def run_source(context, cases, artifacts):
    evidence = {}
    for variant in ('baseline', 'mutant'):
        label = 'transparent-source-' + variant
        body = source_unit(variant == 'mutant')
        replies, launch = shared.launch(context, cases, artifacts, label, body, _SOURCE_IDS, _SOURCE_REQUESTS)
        context.check(label, launch, body, _SOURCE_IDS, _SOURCE_REQUESTS, replies)
        if not compare(replies, _SOURCE_EXPECTED[variant]):
            raise ValueError(f'{label}: source predicate did not distinguish the independent witness')
        evidence[variant] = {'execution': launch, 'responses': replies}
    return evidence


def verify_source(context, evidence):
    if not isinstance(evidence, dict) or set(evidence) != {'baseline', 'mutant'}:
        raise ValueError('source predicate evidence inventory mismatch')
    invocations = []
    for variant in ('baseline', 'mutant'):
        label = 'transparent-source-' + variant
        row = evidence[variant]
        if not isinstance(row, dict) or set(row) != {'execution', 'responses'} or not compare(row['responses'], _SOURCE_EXPECTED[variant]):
            raise ValueError(f'{label}: source witness mismatch')
        context.check(label, row['execution'], source_unit(variant == 'mutant'), _SOURCE_IDS, _SOURCE_REQUESTS, row['responses'])
        invocations.append(row['execution']['invocation'])
    return invocations
