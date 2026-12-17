"""Isolated, executable mutations of the experimental ZIP 219 component.

Each witness is compared with an exact independently constructed mutant outcome;
compilation failures and merely different JSON are never counted as kills.
"""
from copy import deepcopy
import json

import v7_mutations as mutations
import v7_mutation_audit as proof
import v7_reference as ref
import zip219_cases as corpus
import zip219_reference as oracle

Fault = mutations.Fault
NS = 'Zcash.Experimental.NU8.Zip219.'

FAULTS = (
    Fault('sign-reversed', 'sign-negative', 'sign-zero', (('RuleExec', 'f.balance < 0', 'f.balance > 0'),)),
    Fault('sign-strict', 'sign-zero', 'sign-positive', (('RuleExec', 'f.balance < 0', 'f.balance ≤ 0'),)),
    Fault('activation-late', 'activation-at', 'activation-after', (('RuleExec', 'cut.parent.height + 1))', 'cut.parent.height))'),)),
    Fault('activation-early', 'activation-before', 'activation-at', (('RuleExec', 'cut.parent.height + 1))', 'cut.parent.height + 2))'),)),
    Fault('unscheduled-active', 'activation-unscheduled', 'activation-at', (('RuleExec', 'activeAt p.consensus.activations.nu8 (cut.parent.height + 1)', '(p.consensus.activations.nu8.isNone || activeAt p.consensus.activations.nu8 (cut.parent.height + 1))'),)),
    Fault('invalid-profile-bypass', 'activation-order', 'sign-positive', (('RuleExec', 'if !validProfile p then', 'if false then'),)),
    Fault('candidate-bypass', 'candidate-mismatch', 'sign-positive', (('RuleExec', 'cut.height != cut.parent.height + 1 || cut.height ≥ 2^32', 'cut.height ≥ 2^32'),)),
    Fault('omit-coinbase', 'coinbase-zero-output', 'ordinary-zero-transfer', (('RuleExec', 'f.coinbase && f.outputs != 0', 'false'),)),
    Fault('ordinary-output-ban', 'ordinary-zero-transfer', 'coinbase-no-output', (('RuleExec', 'f.coinbase && f.outputs != 0', 'f.outputs != 0'),)),
    Fault('mixed-input-ban', 'mixed-input', 'coinbase-no-output', (('RuleExec', 'f.coinbase && f.outputs != 0', '(f.coinbase || (f.legacyInputs.any (· > 0) && f.spends > 0)) && f.outputs != 0'),)),
    Fault('legacy-coinbase-index', 'ordinary-zero-transfer', 'coinbase-no-output', (('BatchExec', '(extractFacts c).map fun f => (f, decidePolicy active f)', '(extractFacts c).map fun f => let f := { f with coinbase := i == 0 }; (f, decidePolicy active f)'),)),
    Fault('missing-delta-payload', 'v7-output-no-delta', 'v7-no-sapling', (('ModernExec', 'return facts7 v s', 'return facts7 v (if (s.bind fun x => x.owner.physical).isNone then none else s)'),), ('v7-other-delta-no-sapling-delta',)),
    Fault('wrong-pool-delta', 'v7-sapling-positive-other-negative', 'v7-no-sapling', (('ModernExec', 's.owner.physical,', '(v.deltas.find? (fun e => e.item.key.typeId == 3)).map (fun e => e.item.body),'),)),
    Fault('v7-no-coinbase', 'v7-coinbase-effecting', 'v7-no-sapling', (('ModernExec', 'v.effects.any (fun e => e.item.key.typeId == 1)', 'v.effects.any (fun e => e.item.key.typeId == 1) && false'),)),
    Fault('v7-delta-coinbase', 'v7-coinbase-effecting', 'v7-no-sapling', (('ModernExec', 'v.effects.any (fun e => e.item.key.typeId == 1)', 'v.deltas.any (fun e => e.item.key.typeId == 1)'),), ('v7-coinbase-delta-only',)),
    Fault('v7-narrow-coinbase', 'v7-large-type', 'v7-no-sapling', (('ModernExec', 'e.item.key.typeId == 1', 'e.item.key.typeId % 4294967296 == 1'),)),
    Fault('unsupported-as-absent', 'v7-unknown-sapling', 'v7-no-sapling', (('ModernExec', 'else .error .unsupportedSapling', 'else .ok (facts7 v none)'),)),
    Fault('batch-first-only', 'batch-offsetting', 'sign-positive', (('BatchExec', '(f, decidePolicy active f)', '(f, if i == 0 then .allowed else decidePolicy active f)'),)),
    Fault('amount-head-only', 'batch-late-negative', 'batch-ordered-unequal', (
        ('BatchExec', 'let amount := (rows.mapM Row.accepted).map (transition p.consensus start)',
         'let amount := if rows.head?.any (fun row => row.accepted.isNone) then none else '
         '(rows.mapM (fun (row : Row) => row.outcome.toOption.map Prod.fst)).map (transition p.consensus start)'),)),
    Fault('batch-duplicate', 'batch-ordered-unequal', 'sign-positive', (('BatchExec', '(cs.zipIdx start).map fun (c,i) => inspectOne active c i', '(cs.zipIdx start).map fun (c,i) => inspectOne active (cs.headD c) i'),), ('batch-equal-distinct',)),
    Fault('stale-summary', 'batch-ordered-unequal', 'sign-positive', (('BatchExec', '(cs.zipIdx start).map fun (c,i) => inspectOne active c i', '(cs.zipIdx start).map fun (c,i) => let row := inspectOne active c i; { row with outcome := (inspectOne active (cs.headD c) i).outcome }'),)),
    Fault('batch-net', 'batch-offsetting', 'sign-positive', (('BatchExec', '(cs.zipIdx start).map fun (c,i) => inspectOne active c i', 'let net := cs.foldl (fun n c => n + ((extractFacts c).toOption.map Facts.balance).getD 0) 0\n  (cs.zipIdx start).map fun (c,i) => let row := inspectOne active c i; { row with outcome := row.outcome.map fun (f,d) => (f, if d == .negative && net ≥ 0 then .allowed else d) }'),)),
    Fault('wire-branch', 'branch-mutated', 'sign-positive', (('BatchExec', '(f, decidePolicy active f)', '(f, decidePolicy (active || f.branch == 0x42e13092) f)'),)),
    Fault('claimed-height', 'claimed-height-mutated', 'sign-positive', (
        ('BatchExec', 'def inspectOne (active : Bool) (c : Cursor) (i : Nat) : Row :=',
         'def inspectOne (active : Bool) (activation : Option Nat) (c : Cursor) (i : Nat) : Row :='),
        ('BatchExec', '(f, decidePolicy active f)',
         '(f, decidePolicy (if f.coinbase then (match Zcash.Transaction.V6.decodeExact c with | .ok v => (match v.inputs with | [input] => activation.any (fun h => h ≤ ((input.scriptSig.extract c.bytes).get! 0).toNat) | _ => active) | .error _ => active) else active) f)'),
        ('BatchExec', 'def inspectAll (active : Bool) (cs : List Cursor) (start : Nat := 0) : List Row :=',
         'def inspectAll (active : Bool) (activation : Option Nat) (cs : List Cursor) (start : Nat := 0) : List Row :='),
        ('BatchExec', 'inspectOne active c i', 'inspectOne active activation c i'),
        ('BatchExec', 'inspectAll active cs', 'inspectAll active p.consensus.activations.nu8 cs'))),
    Fault('amount-sign', 'amount-prefix-zero', 'sign-zero', (('BalanceExec', 'checkedSignedAdd consensus start x.flow.delta', 'checkedSignedAdd consensus start x.balance'),)),
    Fault('checker-omitted', 'sign-negative', 'sign-positive', (('BatchExec', '(f, decidePolicy active f)', '(f, if active then .allowed else .inactive)'),)),
    Fault('coupled-zero-output', 'coinbase-zero-output', 'sign-positive', (
        ('RuleSpec', '(f.coinbase = true → f.outputs = 0)', '(f.coinbase = true → f.balance = 0 ∨ f.outputs = 0)'),
        ('RuleExec', 'f.coinbase && f.outputs != 0', 'f.coinbase && f.balance != 0 && f.outputs != 0'))),
)


def sources():
    root = proof.ROOT / 'lean'
    owner = root / 'Zcash/Experimental/NU8/Zip219'
    names = ('Facts', 'RuleSpec', 'RuleExec', 'LegacySpec', 'LegacyExec', 'ModernSpec', 'ModernExec', 'BalanceSpec', 'BalanceExec', 'BatchSpec', 'BatchExec', 'RuleProofs')
    parts = {name: (owner / f'{name}.lean').read_text() for name in names}
    parts['Probe'] = (root / 'Zcash/Runtime/Zip219Probe.lean').read_text()
    return parts


def assemble(parts, fault=None, *, prove=None):
    if prove is None:
        prove = fault is None or fault.name == 'coupled-zero-output'
    sources = parts.copy()
    if fault:
        for module, before, after in fault.edits:
            if sources[module].count(before) != 1:
                raise ValueError(f'{fault.name}: invalid mutant anchor: {module}')
            sources[module] = sources[module].replace(before, after)
    modules = ('Facts', 'RuleSpec', 'RuleExec', 'LegacySpec', 'LegacyExec', 'ModernSpec', 'ModernExec', 'BalanceSpec', 'BalanceExec', 'BatchSpec', 'BatchExec', 'Probe')
    body = mutations.compose(sources, modules, proof.ZIP219)
    bodies = []
    if prove:
        original = sources['RuleProofs']
        if original.count('theorem decidePolicy_iff') != 1 or original.count('theorem Permitted.effect') != 1:
            raise ValueError('invalid ZIP 219 proof boundaries')
        theorem = original[original.index('theorem decidePolicy_iff'):original.index('theorem Permitted.effect')]
        if fault and fault.name == 'coupled-zero-output':
            for before, after in (
                    ('by_cases count : f.outputs = 0 <;>',
                     'by_cases count : f.outputs = 0 <;> by_cases zero : f.balance = 0 <;>'),
                    ('cb, neg, count, Decision.passes', 'cb, neg, count, zero, Decision.passes')):
                if theorem.count(before) != 1:
                    raise ValueError(f'{fault.name}: invalid proof anchor')
                theorem = theorem.replace(before, after)
        bodies.extend(['public section', 'namespace Zcash.Experimental.NU8.Zip219', theorem,
                       'end Zcash.Experimental.NU8.Zip219', 'end'])
    if fault and fault.name == 'coupled-zero-output':
        bodies.extend(['namespace Zcash.Experimental.NU8.Zip219',
                       'example : Permitted true ⟨6, 0x37a5165b, true, some 0, 0, 1, true, some 1⟩ := by simp [Permitted, Facts.balance]',
                       'end Zcash.Experimental.NU8.Zip219'])
    return body + '\n'.join(bodies) + '\n'


def _recompute(result, request):
    rows = result['transactions']
    for row in rows:
        if 'facts' not in row:
            continue
        f = row['facts']
        b = int(f['balance'])
        row['delta'] = str(-b)
        row['decision'] = ('inactive' if not result['active'] else 'negative' if b < 0 else
                           'coinbaseOutputs' if f['coinbase'] and int(f['outputs']) else 'allowed')
    _amount(result, request)


def _amount(result, request):
    rows = result['transactions']
    result['amount'] = None
    if not all('facts' in r and r['decision'] in ('inactive', 'allowed') for r in rows):
        return
    balance = int(request['balance'])
    if not 0 <= balance <= oracle.MAX_MONEY:
        result['amount'] = {'error': 'parentRange'}
        return
    amounts = []
    for row in rows:
        delta = int(row['delta'])
        if abs(delta) > oracle.MAX_MONEY:
            result['amount'] = {'error': 'operandRange', 'ordinal': row['ordinal']}; return
        balance += delta
        if not 0 <= balance <= oracle.MAX_MONEY:
            result['amount'] = {'error': 'poolRange', 'ordinal': row['ordinal']}; return
        amounts.append(str(balance))
    result['amount'] = {'balances': amounts}


def intended(name, row, actual):
    expected, request = deepcopy(row['expected']), row['request']
    if name in ('activation-late', 'activation-early', 'unscheduled-active', 'invalid-profile-bypass', 'candidate-bypass'):
        altered = deepcopy(request)
        if name == 'activation-late': altered['activation'] = str(int(altered['activation']) + 1)
        elif name == 'activation-early': altered['activation'] = str(int(altered['activation']) - 1)
        elif name == 'unscheduled-active': altered['activation'] = '500'
        elif name == 'invalid-profile-bypass': altered['activation'] = '500'
        else: altered['candidate'] = str(int(altered['parent']) + 1)
        expected = oracle.observe(altered)
    else:
        rows = expected['transactions']
        if name == 'missing-delta-payload':
            rows[0]['facts'].update(present=False, physical=None, spends='0', outputs='0')
        elif name == 'wrong-pool-delta':
            rows[0]['facts'].update(physical='-9', balance='-9')
        elif name in ('v7-no-coinbase', 'v7-delta-coinbase', 'legacy-coinbase-index'):
            rows[0]['facts']['coinbase'] = (name == 'legacy-coinbase-index' or
                                             row['id'] == 'v7-coinbase-delta-only')
        elif name == 'v7-narrow-coinbase': rows[0]['facts']['coinbase'] = True
        elif name == 'unsupported-as-absent':
            rows[0].pop('error'); rows[0]['facts'] = {'version':'7', 'branch':'933566043', 'present':False, 'physical':None, 'balance':'0', 'spends':'0', 'outputs':'0', 'coinbase':False, 'legacyInputs':None}
        elif name == 'batch-duplicate':
            rows[1] = deepcopy(rows[0]); rows[1]['ordinal'] = '1'
        elif name == 'stale-summary': rows[1]['facts'] = deepcopy(rows[0]['facts'])
        _recompute(expected, request)
        if name in ('sign-reversed', 'sign-strict', 'omit-coinbase', 'ordinary-output-ban', 'mixed-input-ban', 'batch-first-only', 'batch-net', 'checker-omitted', 'coupled-zero-output', 'wire-branch', 'claimed-height'):
            rows[0]['decision'] = {'sign-reversed':'allowed', 'sign-strict':'negative', 'omit-coinbase':'allowed', 'ordinary-output-ban':'coinbaseOutputs', 'mixed-input-ban':'coinbaseOutputs', 'batch-first-only':'allowed', 'batch-net':'allowed', 'checker-omitted':'allowed', 'coupled-zero-output':'allowed', 'wire-branch':'negative', 'claimed-height':'inactive'}[name]
            if name == 'claimed-height':
                rows[1]['decision'] = 'inactive'
            _amount(expected, request)
        elif name == 'amount-head-only':
            expected['amount'] = {'balances': ['99', '100']}
        elif name == 'amount-sign':
            expected['amount'] = {'balances': ['2', '2']}
    return not ref.compare(row['expected'], actual) and ref.compare(expected, actual)


def countermodel(parts):
    """Weaken only the source predicate; leave the real checker untouched."""
    fault = Fault('source-only', '', '', (
        ('RuleSpec', '(f.coinbase = true → f.outputs = 0)',
         '(f.coinbase = true → f.balance = 0 ∨ f.outputs = 0)'),))
    return (assemble(parts, fault, prove=False) +
            '\nnamespace Zcash.Experimental.NU8.Zip219\n'
            'theorem zeroOutputCountermodel : Permitted true '
            '⟨6, 0x37a5165b, true, some 0, 0, 1, true, some 1⟩ := by simp [Permitted, Facts.balance]\n'
            'theorem unchangedCheckerRejects : decidePolicy true '
            '⟨6, 0x37a5165b, true, some 0, 0, 1, true, some 1⟩ = .coinbaseOutputs := by decide\n'
            'end Zcash.Experimental.NU8.Zip219\n')


def _check_baseline(context, evidence, parts, checked):
    rows = {r['id']: r for r in checked}
    ids = sorted({case for f in FAULTS for case in (f.control, f.witness, *f.companions)})
    context.check('zip219-baseline', evidence, assemble(parts), ids,
                  [rows[i]['request'] for i in ids], [rows[i]['expected'] for i in ids])


def run(context, checked, cases, artifacts, *, required):
    parts = sources()
    planned, outcomes, baseline = mutations.execute(context, checked, cases, artifacts, required,
                                                    FAULTS, parts, assemble, intended, 'zip219-')
    coupled = next(x for x in outcomes if x['fault'] == 'coupled-zero-output')
    coupled['baselineElaboration'] = baseline
    row = next(r for r in checked if r['id'] == 'coinbase-zero-output')
    body = countermodel(parts)
    replies, evidence = mutations.launch(context, cases, artifacts, 'zip219-source-only', body,
                                         [row['id']], [row['request']])
    if not ref.compare(replies[0], row['expected']):
        raise ValueError('source-only: unchanged checker did not reject countermodel')
    coupled['sourceCountermodel'] = {**evidence, 'response': replies[0]}
    return planned, outcomes


def verify_outcomes(expected, planned, outcomes, checked, *, context):
    corpus.validate_inventory(checked)
    for row, pin in zip(checked, json.loads(corpus.FIXTURE.read_bytes())['requests'], strict=True):
        proof.require(corpus.digest(row['expected']) == pin['expectedHash'], f"{row['id']}: reference drift")
    parts = sources()
    result = mutations.verify_suite(expected, planned, outcomes, checked, context, FAULTS,
                                    parts, assemble, intended, 'zip219-')
    row = next(r for r in checked if r['id'] == 'coinbase-zero-output')
    coupled = next(x for x in outcomes if x['fault'] == 'coupled-zero-output')
    _check_baseline(context, coupled['baselineElaboration'], parts, checked)
    evidence = coupled['sourceCountermodel']
    if not ref.compare(evidence.get('response'), row['expected']):
        raise ValueError('source-only: altered checker response')
    context.check('zip219-source-only', evidence, countermodel(parts), [row['id']],
                  [row['request']], [row['expected']])
    return result
