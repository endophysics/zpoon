"""Focused independent ZIP 219 source, policy, and frozen-inventory controls."""
import copy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import zip219_cases as cases
import zip219_reference as ref


class ReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = cases.cases()
        cls.by_id = {row['id']: row for row in cls.rows}

    def result(self, ident):
        return ref.observe(self.by_id[ident]['request'])

    def test_inventory_and_frozen_expectations(self):
        cases.validate_inventory(self.rows)
        frozen = json.loads(cases.FIXTURE.read_text())['requests']
        for row, expected in zip(self.rows, frozen):
            with self.subTest(id=row['id']):
                self.assertEqual(cases.digest(ref.observe(row['request'])), expected['expectedHash'])
        for mutation in ('omit', 'substitute', 'reorder', 'duplicate', 'context', 'family'):
            bad = copy.deepcopy(self.rows)
            if mutation == 'omit': bad.pop()
            if mutation == 'substitute': bad[0] = copy.deepcopy(bad[1])
            if mutation == 'reorder': bad[0], bad[1] = bad[1], bad[0]
            if mutation == 'duplicate': bad.append(copy.deepcopy(bad[0]))
            if mutation == 'context': bad[0]['request']['parent'] = '8'
            if mutation == 'family': bad[0]['family'] = 'unrelated'
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                cases.validate_inventory(bad)

    def test_context_and_priority(self):
        for ident, active, decision in [('activation-before',False,'inactive'),('activation-at',True,'negative'),
                                         ('activation-after',True,'negative'),('activation-unscheduled',False,'inactive'),
                                         ('branch-mutated',False,'inactive'),('active-old-branch',True,'negative')]:
            result = self.result(ident)
            self.assertEqual((result['active'], result['transactions'][0]['decision']), (active, decision), ident)
        for ident in ('activation-order','activation-domain'):
            self.assertEqual(self.result(ident), {'error':'invalidDeployment'})
        for ident in ('candidate-mismatch','candidate-overflow'):
            self.assertEqual(self.result(ident), {'error':'unresolvedCandidate'})
        self.assertEqual(self.result('coinbase-negative-output')['transactions'][0]['decision'], 'negative')
        self.assertEqual(self.result('coinbase-zero-output')['transactions'][0]['decision'], 'coinbaseOutputs')
        self.assertEqual(self.result('coinbase-preactivation')['transactions'][0]['decision'], 'inactive')
        self.assertEqual([x['decision'] for x in self.result('claimed-height-mutated')['transactions']], ['coinbaseOutputs']*2)

    def test_source_and_decision_distinctions(self):
        for ident, balance, decision in [('sign-negative','-1','negative'),('sign-zero','0','allowed'),('sign-positive','1','allowed')]:
            row = self.result(ident)['transactions'][0]
            self.assertEqual((row['facts']['balance'],row['decision'],row['delta']), (balance,decision,str(-int(balance))))
        mixed = self.result('mixed-input')['transactions'][0]
        self.assertEqual((mixed['decision'], mixed['facts']['legacyInputs'], mixed['facts']['spends'], mixed['facts']['outputs']), ('allowed','1','1','1'))
        absent = self.result('absent-sapling')['transactions'][0]['facts']
        self.assertEqual((absent['present'],absent['physical'],absent['balance']), (False,None,'0'))
        for ident in ('v7-output-no-delta','v7-other-delta-no-sapling-delta'):
            row = self.result(ident)['transactions'][0]
            self.assertEqual((row['facts']['present'],row['facts']['physical'],row['facts']['outputs'],row['decision']), (True,None,'1','allowed'))
        row = self.result('v7-sapling-positive-other-negative')['transactions'][0]
        self.assertEqual((row['facts']['balance'],row['decision']), ('1','allowed'))
        for ident in ('v7-coinbase-effecting','v7-coinbase-unknown-variant','v7-coinbase-nonzero-delta'):
            row = self.result(ident)['transactions'][0]
            self.assertEqual((row['facts']['coinbase'],row['decision']), (True,'coinbaseOutputs'))
        self.assertFalse(self.result('v7-large-type')['transactions'][0]['facts']['coinbase'])
        self.assertFalse(self.result('v7-coinbase-delta-only')['transactions'][0]['facts']['coinbase'])
        self.assertFalse(self.result('v7-no-sapling')['transactions'][0]['facts']['present'])
        for ident in ('v7-unknown-sapling','v7-delta-only-variant'):
            self.assertEqual(self.result(ident)['transactions'][0]['error'], 'unsupportedSapling')
        self.assertEqual(self.result('v7-other-opaque')['transactions'][0]['decision'], 'allowed')
        for ident in ('malformed-group','malformed-truncated','v7-malformed-payload','v7-delta-only-known','v7-mismatched-variant'):
            self.assertEqual(self.result(ident)['transactions'][0]['error'], 'malformed')
        self.assertEqual(self.result('unsupported-version')['transactions'][0]['error'], 'unsupportedFormat')

    def test_late_rejection(self):
        for ident, donors in (
            ('batch-late-negative', ('sign-positive', 'sign-negative')),
            ('batch-late-coinbase', ('mixed-input', 'coinbase-zero-output')),
            ('batch-late-v7-coinbase', ('sign-positive', 'v7-coinbase-unknown-variant')),
            ('batch-middle-unsupported', ('sign-positive', 'v7-unknown-sapling', 'mixed-input')),
            ('batch-middle-malformed', ('v7-no-sapling', 'malformed-truncated', 'sign-positive')),
        ):
            with self.subTest(case=ident):
                rows = [dict(self.result(d)['transactions'][0], ordinal=str(i)) for i, d in enumerate(donors)]
                self.assertEqual(self.result(ident), {'active': True, 'transactions': rows, 'amount': None})
        txs = self.by_id['batch-offsetting']['request']['transactions'][::-1]
        for ident in ('batch-late-negative', 'batch-late-inactive'):
            self.assertEqual(self.by_id[ident]['request']['transactions'], txs)
        inactive = self.result('batch-late-inactive')
        self.assertEqual([r['decision'] for r in inactive['transactions']], ['inactive', 'inactive'])
        self.assertEqual(inactive['amount'], {'balances': ['99', '100']})

    def test_ordered_amount_and_full_coverage(self):
        row = self.result('batch-offsetting')
        self.assertEqual([x['decision'] for x in row['transactions']], ['negative','allowed'])
        self.assertIsNone(row['amount'])
        self.assertEqual(self.result('batch-ordered-unequal')['amount'], {'balances':['2','0']})
        self.assertEqual(self.result('amount-prefix-zero')['amount'], {'balances':['0','0']})
        self.assertEqual(self.result('amount-overdraw')['amount'], {'error':'poolRange','ordinal':'0'})
        self.assertEqual(self.result('amount-parent-range')['amount'], {'error':'parentRange'})
        self.assertEqual(self.result('amount-operand-range')['amount'], {'error':'operandRange','ordinal':'0'})
        rows = self.result('source-errors-all-rows')['transactions']
        self.assertEqual([r['ordinal'] for r in rows], ['0','1','2'])
        self.assertEqual((rows[0]['error'], rows[1]['decision'], rows[2]['decision']), ('malformed','allowed','negative'))
        rows = self.result('batch-equal-distinct')['transactions']
        self.assertNotEqual(rows[0]['source'],rows[1]['source'])
        self.assertEqual(rows[0]['facts'],rows[1]['facts'])
        self.assertEqual(self.result('pre-nu8-genuine')['transactions'][0]['decision'], 'inactive')
        original = self.result('pre-nu8-original-interval')['transactions'][0]
        self.assertEqual(original['facts'], self.result('pre-nu8-genuine')['transactions'][0]['facts'])
        self.assertEqual(original['source']['start'], '6976')
        self.assertEqual(self.result('bounded-pair')['amount'], {'balances':['1','0']})
        for name in ('trailing-v6', 'trailing-v7', 'v7-explicit-zero'):
            self.assertEqual(self.result(name)['transactions'][0]['error'], 'malformed')
        self.assertEqual(self.result('amount-parent-high')['amount'], {'error':'parentRange'})
        self.assertEqual(self.result('amount-upper-overflow')['amount'], {'error':'poolRange','ordinal':'0'})
        self.assertEqual(self.result('amount-failed-prefix')['amount'], {'error':'poolRange','ordinal':'1'})
        self.assertEqual(self.result('empty-batch')['amount'], {'balances':[]})
        self.assertEqual(self.result('repeat-after-failures'), self.result('sign-positive'))


if __name__ == '__main__':
    unittest.main()
