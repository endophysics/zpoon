"""Compile fee and reserve mutations in isolation; require a preserved positive and the exact target."""
from copy import deepcopy

import v7_mutation_audit as proof
import v7_mutations as mutations
import v7_reference as wire
from v7_handoff import require

Fault = mutations.Fault
A = 'bound-mixed-witness-a'
B = 'bound-witness-b'
ZERO = 'omitted-zero'
SOURCE = ('ModernSpec', '0 ≤ -delta v 5 ∧ -delta v 5 ≤ m', '-1 ≤ -delta v 5 ∧ -delta v 5 ≤ m')
CHECK = ('ModernExec', 'delta v 5 ≤ 0 && -delta v 5 ≤ m', 'delta v 5 ≤ 1 && -delta v 5 ≤ m')
COLLECT = 'enforce (delta v 5 = fees) "collection"'
CB = 'r.subsidy - f.total - r.base.feeContribution'

FAULTS = (
    Fault('sign-reversal','ordinary-fee',ZERO, (('ModernExec',CHECK[1],'0 ≤ delta v 5 && -delta v 5 ≤ m'),)),
    Fault('coupled-sign','ordinary-positive-fee','ordinary-fee',(SOURCE,CHECK)),
    Fault('coupled-direction', 'ironwood-zero-flags-4', 'ironwood-zero-flags-6', (
        ('ModernSpec', 'x.isNone = true ∨ enabled', 'ownedBalance x = 0 ∨ enabled'),
        ('ModernExec', 'x.isNone || enabled', 'decide (ownedBalance x = 0) || enabled')),
        ('orchard-zero-flags-0', 'ironwood-zero-flags-0')),
    Fault('fee-plus-donation', A, B, (('BatchSpec','t.ordinary.map fun r => r.detail.paid',
        't.ordinary.map fun r => r.detail.paid + r.detail.voluntary'),)),
    Fault('omit-first-removal', A, 'bound-ordinary-removal-only', (('BatchSpec',
        't.rows.map fun r => r.detail.voluntary', 't.ordinary.map fun r => r.detail.voluntary'),)),
    Fault('individual-floors', A, B, (('BatchExec','  enforce (f.subsidy = r.subsidy)',
        '  let c := (t.ordinary.map fun x => Zcash.Accounting.Historical.nsmFeeContribution x.detail.paid).sum\n'
        '  let r := {r with base := {r.base with feeContribution := c, minerFees := t.fees - c}}\n'
        '  enforce (f.subsidy = r.subsidy)'),)),
    Fault('net-collection',A,'bound-round-0',(('BatchExec',COLLECT,'enforce (delta v 5 = r.base.minerFees) "collection"'),)),
    Fault('double-debit',A,'bound-round-0',(('BatchExec',CB,CB+' - r.base.feeContribution'),)),
    Fault('unsigned-coinbase',B,A,(('BatchExec',CB,'max 0 ('+CB+')'),)),
    Fault('current-reissuance','bound-reissue-huge-current',B,(('ReserveExec',
        'fees parent (nsmFractionNumerator co)', 'fees (parent + voluntary) (nsmFractionNumerator co)'),)),
    Fault('second-seed',A,ZERO,(('ReserveExec','base.childReserve + voluntary',
        'base.childReserve + voluntary + ((co.nu7.map (·.initialNsmValueBalance)).getD 0)'),)),
    Fault('double-credit',A,B,(('ReserveExec','base.childReserve + voluntary','base.childReserve + 2 * voluntary'),)),
    Fault('block-only','bound-opposite-imbalances',A,(
        ('ModernExec','if Balance7 v then','if True then'),
        ('BatchExec','  let r ← need "reserve"',
         '  let net : Int := (t.rows.map fun row => match row.detail with\n'
         '    | .old _ => (0 : Int)\n    | .modern v .. => (v.deltas.map fun x => x.item.body).sum).sum\n'
         '  enforce (net = 0) "balance"\n  let r ← need "reserve"'))),
    Fault('ignore-legacy',A,B,(('BatchSpec','| .old l => l.fee','| .old _ => 0'),)),
    Fault('wrong-previous','mixed-two-input-ordered',A,(('LegacyExec',
        'PreviousMatches height b.inputs previous','PreviousMatches height b.inputs previous.reverse'),)),
    Fault('invented-transparent','bound-transparent-balanced-bypass',A,(('ModernExec',
        'if Transparent7 v then','if True then'),)),
    Fault('decode-as-accounting', 'bound-transparent-pq-output', 'bound-witness-a', (
        ('ModernExec', 'public import Zcash.Transaction.V7.Shielded.Projection',
         'public import Zcash.Transaction.V7.Shielded.Projection\npublic import Zcash.Transaction.V7.Transparent.Projection'),
        ('ModernExec', 'if Transparent7 v then',
         'let projected := match Transparent.select c.remaining v with\n'
         '    | .ok (.projected _) => true\n'
         '    | _ => false\n'
         '  if Transparent7 v ∨ projected = true then')),
        ('bound-transparent-legacy-output', 'bound-transparent-pq-input', 'bound-transparent-mixed-inputs')),
    Fault('self-subsidy','bound-wrong-cb-subsidy',A,(('BatchExec','b.subsidy = r.subsidy','b.subsidy = b.subsidy'),)),
    Fault('bypass-collection','bound-wrong-collection',A,(('BatchExec',COLLECT,'enforce True "collection"'),)),
    Fault('lost-occurrence',A,ZERO,(('BatchExec','| first :: ordinary => .ok ⟨first,ordinary⟩',
        '| first :: ordinary => .ok ⟨first,ordinary.drop 1⟩'),)),
    Fault('false-completion',A,ZERO,(('Probe','"conditional-accounting"','"complete"'),)),
)


def sources():
    root = proof.ROOT / 'lean/Zcash'
    owner = root / 'Experimental/NU8/Fees'
    parts = {k+s: (owner/f'{k}{s}.lean').read_text() for k in ('Modern','Legacy','Reserve','Batch')
             for s in ('Spec','Exec')}
    parts['Probe'] = (root/'Runtime/FeesProbe.lean').read_text()
    parts['Proofs'] = (owner/'ModernProofs.lean').read_text()
    return parts


def assemble(parts, fault=None, *, prove=None):
    if prove is None:
        prove = fault is None or fault.name in ('coupled-sign', 'coupled-direction')
    original = parts.copy()
    if fault:
        for unit, before, after in fault.edits:
            require(original[unit].count(before) == 1, f'{fault.name}: invalid anchor in {unit}')
            original[unit] = original[unit].replace(before,after)
    formal = original.pop('Proofs')
    imports = ('import Zcash.Transaction.V7.Shielded.ProjectionProofs',
               'meta import Zcash.Transaction.V7.Shielded.ProjectionProofs') if prove else ()
    body = mutations.compose(original, list(original), proof.FEES, extra_imports=imports)
    if prove:
        require(formal.count('namespace Zcash.Experimental.NU8.Fees') == 1 and
                formal.count('theorem bind7_directions ') == 1, 'invalid fee proof boundaries')
        start = formal.index('namespace Zcash.Experimental.NU8.Fees')
        end = formal.index('theorem bind7_directions ', start)
        body += '\npublic section\n' + formal[start:end] + '\nend Zcash.Experimental.NU8.Fees\nend\n'
    return body


def source_only(parts):
    # The weakened sign is admitted by the modified predicate but rejected by
    # the original executable, even for an exactly balanced canonical map.
    return assemble(parts, Fault('source-only','','',(SOURCE,))) + '''
namespace Zcash.Experimental.NU8.Fees
open Zcash.Transaction.V7
theorem sign_counterexample (v : Envelope.View) (a : isCB7 v = false) (b : delta v 5 = 1) :
    Fee7 2100000000000000 v ∧ checkFee7 2100000000000000 v = false := by
  simp [Fee7,checkFee7,a,b]
end Zcash.Experimental.NU8.Fees
'''


REJECT = {'sign-reversal':'fee','fee-plus-donation':'collection','individual-floors':'coinbaseDelta',
          'net-collection':'collection','double-debit':'coinbaseDelta','unsigned-coinbase':'coinbaseDelta',
          'current-reissuance':'funding','ignore-legacy':'collection','wrong-previous':'previous',
          'lost-occurrence':'collection'}


def intended(name, row, actual):
    import fees_reference as oracle
    if name in REJECT:
        expected = {'error':REJECT[name]}
    elif name == 'coupled-sign':
        src = row['request']['source']
        start = int(src['start']) + 17
        expected = {'scope':'declared-only','request':row['request'],'coinbase':False,
                    'fee':'-1','voluntary':'0','deltas':[
                        ['4','0','-1',str(start),str(start+10)],['5','0','1',str(start+10),str(start+20)]]}
    elif name in ('second-seed','double-credit','omit-first-removal','false-completion'):
        expected = deepcopy(row['expected'])
        if name == 'false-completion':
            expected['scope'] = 'complete'
        else:
            shift = {'second-seed':20001,'double-credit':12,'omit-first-removal':-1}[name]
            for k in ('childReserve','reserveDelta'):
                expected[k] = str(int(expected[k])+shift)
            if name == 'omit-first-removal':
                expected['voluntary'] = '11'
    else:
        # Compute the exact separating trace under just the changed rule, not
        # an oracle that accepts an arbitrary later-stage difference.
        # The boundary gate separately checks these witnesses were projected.
        rule = 'invented-transparent' if name == 'decode-as-accounting' else name
        expected = oracle.observe_bound(row['request'], changed_rule=rule)
        require(expected.get('scope') == 'conditional-accounting', f'{name}: invalid separating input')
    return not wire.compare(row['expected'],expected) and wire.compare(expected,actual)


def run(ctx, checked, cases, artifacts, required):
    parts = sources()
    plan, outcomes, baseline = mutations.execute(ctx, checked, cases, artifacts, required, FAULTS,
                                                  parts, assemble, intended, 'fees-')
    target = next(r for r in checked if r['id'] == 'ordinary-positive-fee')
    answers, isolated = mutations.launch(ctx,cases,artifacts,'fees-source-only',source_only(parts),
                                        [target['id']],[target['request']])
    require(wire.compare(answers,[target['expected']]), 'weakened source changed checker')
    return {'planned':plan,'outcomes':outcomes,'baseline':baseline,'sourceOnly':isolated}


def verify(ctx, checked, required, report):
    parts = sources()
    ids = sorted({case for f in FAULTS for case in (f.control, f.witness, *f.companions)})
    by_id = {r['id']:r for r in checked}
    for name, body, selected, evidence in (
        ('fees-baseline',assemble(parts),ids,report['baseline']),
        ('fees-source-only',source_only(parts),['ordinary-positive-fee'],report['sourceOnly'])):
        ctx.check(name,evidence,body,selected,[by_id[k]['request'] for k in selected],
                  [by_id[k]['expected'] for k in selected])
    return mutations.verify_suite(required, report['planned'], report['outcomes'], checked, ctx,
                                  FAULTS, parts, assemble, intended, 'fees-')
