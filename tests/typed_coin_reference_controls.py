"""Independent controls for source-bound coin and effect expectations."""
import io
import json
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import typed_coin_cases
import typed_coin_reference


class TypedCoinReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.requests = {q['id']:q for _,q in typed_coin_cases.cases()}
        cls.results = {k:typed_coin_reference.expected(q) for k,q in cls.requests.items()}

    def test_sprout_creator_source_and_metadata(self):
        raw, coin = typed_coin_cases._sprout_origin(7)
        self.assertEqual(raw.hex(),
            '070000000111111111111111111111111111111111111111111111111111111111111111110000000000ffffffff01140000000000000001510000000000')
        self.assertEqual(coin, {'hash':'25752b67d4f3089c7912fc7da68ed55e8bdb8eac28af0684e7a599b795863d22',
            'index':'0','kind':'legacy','value':'20','script':'51','created':'1',
            'coinbase':False,'version':'7','creator':None})
        q = self.requests['sprout-raw-7-spent-v7']
        self.assertEqual(q['entries'][0]['coin'],coin)
        row = self.results[q['id']]['rows'][1]
        self.assertEqual(row['spent'],[coin])
        self.assertEqual(row['flows'][0],['20','20'])
        self.assertTrue(row['signing']['signatures'])
        retained = self.results['sprout-raw-7-retained']
        self.assertIn(coin,retained['inventory'])

    def test_historical_alias_matrix(self):
        for version in (2,3,7,0x7ffffffe):
            for coinbase in (False,True):
                tag = 'sprout-raw-'+str(version)+('-coinbase' if coinbase else '')
                coin = self.requests[tag+'-retained']['entries'][0]['coin']
                with self.subTest(tag=tag, mode='retained'):
                    self.assertIn(coin,self.results[tag+'-retained']['inventory'])
                for consumer in (5,6,7):
                    with self.subTest(tag=tag, consumer=consumer):
                        result = self.results[tag+'-spent-v'+str(consumer)]
                        self.assertEqual(result['scope'],'conditional-coins')
                        self.assertEqual(result['rows'][1]['spent'],[coin])
                        self.assertEqual(result['rows'][1]['flows'][0][0],'20')
                        self.assertNotIn(coin,result['inventory'])
                if coinbase:
                    self.assertEqual(self.results[tag+'-outputs-v7']['error'],'coinbaseSpend')

    def test_origin_upgrade_boundaries(self):
        for kind in ('raw-7-overwinter','raw-7-before-nu8','pq-origin-sprout','pq-origin-before-nu8'):
            for mode in ('spent','retained'):
                ident=kind+'-'+mode
                self.assertEqual(self.results[ident]['error'],'parent')
                self.assertEqual(self.results[ident]['parent']['entries'],self.requests[ident]['entries'])
        for kind in ('raw-7-at-nu8','pq-origin-at-nu8'):
            for mode in ('spent','retained'):
                self.assertEqual(self.results[kind+'-'+mode]['scope'],'conditional-coins')

    def test_reference_only_restored_raw_version_rule(self):
        # Independent source expectation: unflagged pre-Overwinter raw 7 uses
        # effective V2, so both a consumed and an unrelated output are usable.
        ids=('sprout-raw-7-spent-v7','sprout-raw-7-retained')
        for ident in ids:
            self.assertEqual(self.results[ident]['scope'],'conditional-coins')
        def wrong_rule(coin, activation):
            return coin['version'] != '7' or int(coin['created']) >= activation
        with patch.object(typed_coin_reference,'_origin_supported',wrong_rule):
            for ident in ids:
                mutant=typed_coin_reference.expected(self.requests[ident])
                self.assertEqual(mutant['error'],'parent')
                self.assertNotEqual(mutant.get('scope'),'conditional-coins')
            self.assertEqual(typed_coin_reference.expected(
                self.requests['sprout-raw-2-spent-v7'])['scope'],'conditional-coins')

    def test_transport_refusal(self):
        for ident in ('noncanonical-amount','malformed-pq-commitment'):
            self.assertEqual(self.results[ident],{'error':'transport'})

    def test_adjacent_failure_replacement(self):
        order=[q['id'] for _,q in typed_coin_cases.cases()]
        self.assertEqual(order.index('same-parent-replacement'),order.index('staged-failure')+1)
        failed=self.requests['staged-failure']; replacement=self.requests['same-parent-replacement']
        self.assertEqual(failed['entries'],replacement['entries'])
        self.assertEqual(self.results['staged-failure']['error'],'missing')
        self.assertEqual(self.results['staged-failure']['parent'],self.results['same-parent-replacement']['parent'])
        self.assertEqual(self.results['same-parent-replacement']['rows'][1]['spent'][0],
                         replacement['entries'][0]['coin'])

    def test_selected_branch_and_budget(self):
        for field in ('profile','tip','height'):
            self.assertEqual(self.results['different-funding-'+field]['error'],'context')
        self.assertEqual(self.results['different-deposits']['error'],'funding')
        self.assertEqual(self.results['repeated-occurrence']['error'],'ordinal')
        self.assertEqual(self.results['coinbase-with-input']['error'],'shape')
        for version in ('5','6'):
            self.assertEqual(self.results['v'+version+'-wrong-parent-kind']['error'],'kind')
            self.assertNotIn('error',self.results['v'+version+'-configured-unshielded-spend'])
            self.assertNotIn('error',self.results['bounded-v'+version])
        for version in (5,6,7): self.assertEqual(self.results['wrong-branch-v'+str(version)]['error'],'branch')
        self.assertNotIn('error',self.results['budget-at-limit'])
        self.assertEqual(self.results['budget-over-limit']['error'],'limit')
        self.assertNotIn('error',self.results['successful-demand'])

    def test_pq_coinbase_maturity(self):
        self.assertEqual(self.results['pq-coinbase-maturity-before']['error'],'immature')
        self.assertEqual(self.results['pq-coinbase-pq-output-restricted']['error'],'coinbaseSpend')
        self.assertEqual(self.results['pq-coinbase-legacy-output-restricted']['error'],'coinbaseSpend')
        at=self.results['pq-coinbase-maturity-at']
        self.assertNotIn('error',at)
        self.assertTrue(at['rows'][1]['spent'][0]['coinbase'])
        self.assertNotIn('error',self.results['pq-at-activation'])

    def test_legacy_script_filter_and_pq_commitment(self):
        result=self.results['large-and-embedded-opreturn-before-pq']
        self.assertNotIn('error',result)
        row=result['rows'][1]
        self.assertEqual(row['flows'][0],['20','20'])
        self.assertEqual([x['index'] for x in row['created']],['1','2'])
        self.assertEqual(row['created'][0]['script'],'516a')
        self.assertTrue(row['created'][1]['commitment'].startswith('6a'))

    def test_fees_and_legacy_overflow(self):
        neg=self.results['negative-coinbase-contribution']
        self.assertNotIn('error',neg)
        self.assertEqual((neg['grossFees'],neg['mandatory']),('10','6'))
        self.assertEqual(neg['rows'][0]['deltas'][0][2],'-5')
        result=self.results['positive-parent-reissuance']
        self.assertNotIn('error',result)
        self.assertEqual((result['additional'],result['subsidy']),('1','11'))
        self.assertEqual(self.results['legacy-checked-sum-overflow']['error'],'legacyAmounts')

    def test_changed_amount_reaches_shielded_signer(self):
        a=self.results['shielded-site-transparent-input']['rows'][1]
        b=self.results['shielded-site-changed-amount']['rows'][1]
        self.assertEqual((a['flows'][0],b['flows'][0]),(['20','20'],['21','20']))
        self.assertEqual(b['signing']['signatures'][0]['kind'],'binding')
        self.assertNotEqual(a['signing']['signatures'][0]['digest'],b['signing']['signatures'][0]['digest'])
        amounts=lambda r: next(x['input'] for x in r['signing']['trace'] if x['role']=='amounts')
        self.assertNotEqual(amounts(a),amounts(b))

    def test_cancelled_turnover_is_not_an_inventory_bound(self):
        # Supplied, not history-backed: neither typed input nor either output
        # exceeds MAX. The two physical streams cancel in the settlement.
        result = self.results['gross-overflow-cancelled-net']
        self.assertNotIn('error', result)
        coinbase, transfer = result['rows']
        turnover = str(2 * typed_coin_reference.MAX)
        self.assertEqual(transfer['flows'][0], [turnover, turnover])
        self.assertEqual(transfer['after'], coinbase['after'])

    def test_five_operand_decimal_boundary(self):
        def projected(amount):
            c = typed_coin_cases
            request = self.requests['gross-overflow-cancelled-net'].copy()
            coins = [c._coin(i, amount) for i in range(50, 55)]
            request['entries'] = [c._entry(coin) for coin in coins]
            request['transactions'] = request['transactions'][:1]
            c._add(request, c._tx(ins=[c._input(coin) for coin in coins],
                                  outs=[c.tr.legacy(amount, b'\x51') for _ in coins]))
            return typed_coin_reference.expected(request)['rows'][1]

        small, wide = projected(1_900_000_000_000_000), projected(typed_coin_reference.MAX)
        self.assertEqual(small['after'], wide['after'])
        for row, expected in ((small, '9500000000000000'), (wide, '10500000000000000')):
            self.assertEqual([*row['flows'][0], row['grossIn'], row['grossOut']], [expected] * 4)

    def test_inventory_and_flow(self):
        result=self.results['digest-coupled']
        self.assertNotIn('error',result)
        row=result['rows'][1]
        self.assertEqual(row['flows'][0],['20','20'])
        self.assertEqual(row['spent'][0]['script'],'51')
        self.assertEqual(row['created'][0]['value'],'20')
        self.assertEqual(row['created'][0]['creator'],'1')
        self.assertEqual(len(result['inventory']),2)

    def test_derived_signing_changes(self):
        a=self.results['digest-coupled']['rows'][1]['signing']
        b=self.results['digest-changed-script']['rows'][1]['signing']
        self.assertEqual(a['txid'],b['txid'])
        self.assertNotEqual(a['signatures'][0]['digest'],b['signatures'][0]['digest'])
        self.assertNotEqual(a['signatures'][0]['context'],b['signatures'][0]['context'])
        retagged=self.results['digest-retagged']['rows'][1]['signing']
        self.assertEqual(a['signatures'],retagged['signatures'])

    def test_rejections_preserve_parent(self):
        for ident,error in {'missing':'missing','key-mismatch':'parent','same-height-parent':'parent',
                            'fabricated-creator':'parent','wrong-kind':'kind','cross-kind-repeat':'kind',
                            'v7-origin-before-activation':'parent','parent-unknown-scheme':'parent',
                            'parent-pq-old-version':'parent','null-input':'null',
                            'legacy-consumes-created-pq':'kind',
                            'repeat-in-transaction':'missing','repeat-across-transactions':'missing',
                            'forward-reference':'missing','maturity-before':'immature',
                            'coinbase-spend-outputs':'coinbaseSpend','failed-prefix':'delta',
                            'duplicate-parent-key':'parent','split-kind-parent-key':'parent',
                            'future-parent':'parent','legacy-selection-refused':'selection',
                            'trailing-v5':'framing','trailing-v6':'framing',
                            'duplicate-txid':'duplicate','parent-overwrite':'overwrite',
                            'parent-overwrite-after-spend':'overwrite','same-block-coinbase-spend':'immature',
                            'output-negative':'output','output-over-money':'output',
                            'output-unknown-format':'output','output-unknown-scheme':'output',
                            'missing-site':'site','bad-suffix':'suffix','unsupported-metadata':'metadata',
                            'preactivation':'inactive','unknown-variant':'unsupported','epoch-zero':'branch','trailing-source':'framing'}.items():
            with self.subTest(ident=ident):
                result=self.results[ident]; q=self.requests[ident]
                self.assertEqual(result['error'],error)
                self.assertEqual(result['parent'],{k:q[k] for k in ('context','balances','reserve','entries')})

    def test_index_retention(self):
        result=self.results['skipped-opreturn-before-pq']
        self.assertNotIn('error',result)
        creator=result['rows'][1]
        self.assertEqual([x['index'] for x in creator['created']],['1','2'])
        self.assertEqual(creator['flows'][0],['20','20'])
        self.assertEqual(result['rows'][2]['spent'][0]['index'],'2')

    def test_continuation_and_boundary(self):
        for ident in ('healthy-continuation','two-level-chain','pq-parent-spend','maturity-at','bounded-source','gross-small-net','mixed-chain-v5','mixed-chain-v6','coinbase-pq-creation','legacy-coinbase-v5','legacy-coinbase-v6','amount-zero','amount-maximum','shielded-only','shielded-site-transparent-input','shielded-site-changed-script','mixed-kinds-gross','mixed-kinds-changed-commitment'):
            with self.subTest(ident=ident): self.assertNotIn('error',self.results[ident])

    def test_equal_output_ordinals(self):
        row=self.results['equal-output-distinct-indices']['rows'][1]
        self.assertEqual([x['index'] for x in row['created']],['0','1'])
        self.assertEqual([x['value'] for x in row['created']],['10','10'])

    def test_three_version_chain(self):
        result=self.results['mixed-v5-v7-v6']
        self.assertNotIn('error',result)
        self.assertEqual([x['version'] for x in result['rows']],['7','5','7','6'])
        self.assertEqual(result['rows'][2]['spent'][0]['creator'],'1')
        self.assertEqual(result['rows'][3]['spent'][0]['creator'],'2')

    def test_aggregate_rounding(self):
        result=self.results['aggregate-fee-rounding']
        self.assertNotIn('error',result)
        self.assertEqual((result['grossFees'],result['mandatory'],result['miner']),('2','1','1'))
        mixed=self.results['mixed-legacy-fee-collection']
        self.assertEqual([(r['version'],r['fee']) for r in mixed['rows']],[('7','0'),('5','1'),('6','1')])
        self.assertEqual((mixed['grossFees'],mixed['mandatory'],mixed['miner']),('2','1','1'))

    def test_mixed_kind_coupling_and_unrelated_preservation(self):
        a=self.results['mixed-kinds-gross']
        b=self.results['mixed-kinds-changed-commitment']
        self.assertEqual(a['rows'][1]['flows'][0],['30','30'])
        self.assertEqual(a['rows'][1]['txid'],b['rows'][1]['txid'])
        self.assertNotEqual(a['rows'][1]['signing']['signatures'][0]['digest'],
                            b['rows'][1]['signing']['signatures'][0]['digest'])
        unrelated=self.requests['mixed-kinds-gross']['entries'][2]['coin']
        self.assertIn(unrelated,a['inventory'])

    def test_shielded_signer_commits_to_spent_transparent_coin(self):
        a=self.results['shielded-site-transparent-input']['rows'][1]['signing']
        b=self.results['shielded-site-changed-script']['rows'][1]['signing']
        self.assertEqual(a['txid'],b['txid'])
        self.assertEqual(a['signatures'][0]['kind'],'binding')
        self.assertNotEqual(a['signatures'][0]['digest'],b['signatures'][0]['digest'])


if __name__ == '__main__':
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(TypedCoinReferenceControls)
    class Recorded(unittest.TextTestResult):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.passed = []

        def addSuccess(self, test):
            super().addSuccess(test)
            self.passed.append(test.id().rsplit('.', 1)[-1])

    output=io.StringIO()
    result=unittest.TextTestRunner(stream=output, resultclass=Recorded).run(suite)
    print(json.dumps({'status':'ok' if result.wasSuccessful() else 'failed',
                      'tests':result.passed},sort_keys=True))
    if not result.wasSuccessful():
        sys.stderr.write(output.getvalue())
        sys.exit(1)
