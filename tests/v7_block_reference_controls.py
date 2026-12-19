"""Controls for source-derived block expectations and strict manifest comparison."""
from copy import deepcopy
import hashlib
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_block_cases as corpus
import v7_block_reference as ref


class BlockReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = corpus.cases()
        cls.requests = {ident: request for ident, _, request in cls.rows}

    def result(self, ident):
        return ref.expected(self.requests[ident])

    def test_inventory_and_expected_outcomes(self):
        self.assertEqual(len(self.rows), len(self.requests))
        families = {family for _, family, _ in self.rows}
        self.assertTrue({'grammar','mixture','multiple-v7','tree-duplicate','tree-padding',
                         'empty','bounds','malformed','selector','opaque','resource',
                         'auth-only','typed','context','resolver-dependencies','resolver-cut'} <= families)
        for ident in ('all-grammars','three-distinct-v7','pq-and-shielded',
                      'opaque-framed','prefix-suffix','resolver-two-level-chain'):
            self.assertEqual(self.result(ident)['status'], 'ok', ident)
        for ident in ('opaque-unsupported','opaque-late','exact-suffix','wrong-group',
                      'unknown-flagged-version','zero-count-computed','header-truncated',
                      'count-truncated','map-truncated','transaction-truncated'):
            self.assertEqual(self.result(ident)['status'], 'error', ident)

    def test_every_source_occurrence_is_bound(self):
        q = self.requests['all-grammars']; result = ref.expected(q)
        raw = bytes.fromhex(q['sourceHex'])
        at = result['countSpan'][1]
        for ordinal, item in enumerate(result['occurrences']):
            a, b = item['span']
            self.assertEqual((item['ordinal'], a), (ordinal, at))
            self.assertEqual(item['rawHex'], raw[a:b].hex())
            at = b
        self.assertEqual(at, result['span'][1])

    def test_manifest_controls(self):
        expected = self.result('three-distinct-v7')
        variants = []
        dropped = deepcopy(expected); dropped['occurrences'].pop(); variants.append(dropped)
        extra = deepcopy(expected); extra['occurrences'].append(deepcopy(extra['occurrences'][0])); variants.append(extra)
        swapped = deepcopy(expected); swapped['occurrences'].reverse(); variants.append(swapped)
        shifted = deepcopy(expected)
        a, b = shifted['occurrences'][:2]
        a['rawHex'], b['rawHex'] = b['rawHex'], a['rawHex']
        variants.append(shifted)
        self.assertTrue(ref.compare(expected, deepcopy(expected)))
        for actual in variants: self.assertFalse(ref.compare(expected, actual))
        self.assertFalse(ref.compare({'value':1}, {'value':True}))

    def test_trees_and_authorization_noninterference(self):
        x = self.result('auth-length-original'); y = self.result('auth-length-changed')
        self.assertEqual(x['transactionRoot'], y['transactionRoot'])
        self.assertNotEqual(x['authorizationRoot'], y['authorizationRoot'])
        self.assertNotEqual(x['occurrences'][1]['span'], y['occurrences'][1]['span'])
        p = self.result('legacy-placeholder-padding')['referenceLayers']['authorizationTree']
        self.assertEqual(p['leaves'][0], 'ff'*32)
        self.assertEqual(p['paddedLeaves'][-1], '00'*32)
        self.assertTrue(self.result('duplicate-final-pair')['legacyTailMutated'])
        self.assertTrue(self.result('duplicate-nontail')['duplicateTxids'])
        self.assertFalse(self.result('duplicate-nontail')['legacyTailMutated'])

    def test_context_and_resolver(self):
        self.assertEqual(self.result('context-match')['contextCheck'], 'ok')
        self.assertEqual(self.result('context-header-mismatch')['contextCheck'], 'combined')
        self.assertEqual(self.result('context-reset-history')['contextCheck'], 'combined')
        self.assertEqual(self.result('context-branch-mismatch')['contextCheck'], 'branch')
        self.assertIsNone(self.result('context-other-mode')['combinedCommitment'])
        layers = self.result('context-match')['referenceLayers']['combinedCommitment']
        self.assertEqual(len(bytes.fromhex(layers['input'])), 96)
        self.assertTrue(layers['input'].endswith('00'*32))
        chain = self.result('resolver-two-level-chain')['resolver']
        forward = self.result('resolver-forward-reference')['resolver']
        self.assertEqual(chain['rows'][2]['spent'], chain['rows'][1]['created'])
        self.assertEqual(forward['error'], 'missing')
        self.assertEqual(self.result('resolver-other-epoch')['resolver']['error'], 'epoch')
        self.assertEqual(self.result('resolver-old-alias')['resolver']['error'], 'unsupported:1')
        mixed = self.result('resolver-mixed-v5-v7-v6')['resolver']['rows']
        self.assertEqual([row['version'] for row in mixed], ['7', '5', '7', '6'])
        for creator, consumer in zip(mixed[1:3], mixed[2:], strict=True):
            self.assertEqual(consumer['spent'], creator['created'])

    def test_resolver_cut_binding_and_transport(self):
        positive = self.requests['resolver-single-positive']
        self.assertIn('rows', self.result('resolver-single-positive')['resolver'])
        for ident in ('resolver-cut-height', 'resolver-cut-successor'):
            q = self.requests[ident]
            result = ref.expected(q)
            self.assertEqual(result['contextCheck'], 'ok')
            self.assertEqual(result['resolver']['error'],
                             'Zcash.Experimental.NU8.Block.Resolver.Error.context')
            self.assertEqual(result['resolver']['parent'],
                             {k:q['resolver'][k] for k in ('context','balances','reserve','entries')})
        for field in ('profile', 'revision', 'activation', 'maxSubsidy'):
            q = deepcopy(positive)
            cut = q['context']['cut']
            cut[field] = (cut[field] + '-different' if field in ('profile', 'revision')
                          else str(int(cut[field]) + 1))
            self.assertEqual(ref.expected(q)['resolver']['error'],
                             'Zcash.Experimental.NU8.Block.Resolver.Error.context')
        cases = [row for row in corpus.transport_cases(self.rows) if row[1] == 'resolver-transport']
        self.assertEqual({i for i, _, _ in cases}, {'resolver-transport-' + suffix
                         for suffix in ('inventory', 'id', 'job', 'epoch', 'budget')})
        for ident, family, q in cases:
            self.assertEqual(family, 'resolver-transport')
            message = ('transactions must be derived from the block' if ident.endswith('inventory')
                       else 'foreign resolver request')
            with self.assertRaisesRegex(ref.TransportError, '^' + message + '$'):
                ref.expected(q)
            self.assertEqual(ref.sha_rows(q), ref.sha_rows(positive))
        q = deepcopy(cases[0][2])
        q['context']['history'] = '00'*32
        self.assertEqual(ref.expected(q)['resolver'], {'error':'header'})

    def test_frame_budget_is_checked_in_source_order(self):
        frame_error = 'Zcash.Experimental.NU8.Block.Resolver.Error.frame 1 "budget"'
        for version in (5, 6):
            prefix = f'resolver-v{version}-budget-'
            positive = self.result(prefix + 'exact')
            self.assertEqual(positive['contextCheck'], 'ok')
            self.assertEqual([r['version'] for r in positive['resolver']['rows']], ['7', str(version)])
            start, end = positive['occurrences'][1]['span']
            self.assertEqual(end-start, self.requests[prefix + 'exact']['budget'])
            for label, budget in [('below', end-start-1), ('256', 256)]:
                q = self.requests[prefix + label]
                observed = ref.expected(q)
                self.assertEqual(q['budget'], budget)
                self.assertEqual(observed['occurrences'], positive['occurrences'])
                self.assertEqual((observed['status'], observed['contextCheck']), ('ok', 'ok'))
                self.assertEqual(observed['resolver']['error'], frame_error)
                self.assertEqual(observed['resolver']['parent'], positive['resolver']['parent'])
        overlap = self.result('resolver-frame-before-unsupported')
        self.assertEqual([o['format'] for o in overlap['occurrences']], ['v7', 'v5', 'v1'])
        self.assertEqual(overlap['contextCheck'], 'ok')
        self.assertEqual(overlap['resolver']['error'], frame_error)
        self.assertEqual(overlap['resolver']['parent'], positive['resolver']['parent'])
        self.assertEqual(self.result('resolver-interpreted-old-alias')['resolver']['error'],
                         'Zcash.Experimental.NU8.Block.Resolver.Error.unsupported 1')

    def test_signing_budget_is_not_a_frame_error(self):
        positive = self.result('resolver-signing-positive')
        q = self.requests['resolver-signing-budget']
        observed = ref.expected(q)
        self.assertEqual(observed['contextCheck'], 'ok')
        self.assertEqual(observed['occurrences'], positive['occurrences'])
        self.assertEqual(observed['resolver']['parent'], positive['resolver']['parent'])
        self.assertEqual(observed['resolver']['error'], 'budget')
        trace = positive['resolver']['rows'][1]['signing']['trace']
        self.assertEqual([r['role'] for r in trace if len(bytes.fromhex(r['input'])) > q['budget']], ['signature'])

    def test_preparation_precedes_evidence_decoding(self):
        failures = {'shielded-prepare-missing': 'missing', 'shielded-prepare-not-v7': 'notV7',
                    'shielded-prepare-epoch': 'epoch', 'shielded-decode-foreign-echo': 'echo',
                    'shielded-decode-nonboolean': 'Bool expected', 'shielded-decode-short-message': 'message',
                    'shielded-decode-cardinality': 'cardinality',
                    'shielded-decode-orchard-identity-epk-rejected': 'representation',
                    'shielded-decode-orchard-identity-epk-empty': 'cardinality',
                    'shielded-decode-orchard-noncanonical-nf-empty': 'cardinality',
                    'shielded-decode-sapling-identity-epk-rejected': 'representation',
                    'shielded-decode-sapling-identity-epk-empty': 'cardinality'}
        for ident, family, q in corpus.transport_cases(self.rows):
            if family == 'resolver-transport':
                continue
            preparation = family == 'shielded-preparation'
            error = ref.PreparationError if preparation else ref.EvidenceError
            message = '^' + failures.pop(ident) + '$'
            with self.assertRaisesRegex(error, message):
                ref.expected(q)
            if preparation:
                with self.assertRaisesRegex(error, message):
                    ref.expected(dict(q, interpreted=None))
        self.assertFalse(failures)

    def test_binding_key_checks_follow_the_owner(self):
        for pool, positive in [('orchard', 'resolver-shielded-finish'), ('ironwood', 'resolver-ironwood-positive'),
                               ('sapling', 'resolver-sapling-positive')]:
            original = self.requests[positive]
            first = original['interpreted'][0]
            self.assertEqual(first['request']['pool'], pool)
            self.assertEqual(self.result(positive)['resolver']['shielded']['attempts'][0]['outcome'], 'covered')
            key = bytearray.fromhex(first['derived'])
            key[-1] ^= 0x80
            if pool == 'sapling':
                variants = {'coherent': 'association'}
                self.assertNotEqual(ref.sapling.point(key), ref.sapling.IDENTITY)
            else:
                variants = {'derived-only': 'association', 'binding-only': 'association',
                            'coherent': 'covered', 'coherent-false-proof': 'invalid'}
                self.assertIsNotNone(ref.action._point(key, 'binding'))
            for label, outcome in variants.items():
                ident = f'resolver-{pool}-{label}'
                q = self.requests[ident]
                self.assertEqual((q['sourceHex'], q['job']), (original['sourceHex'], original['job']))
                expected = deepcopy(original['interpreted'])
                if label != 'binding-only':
                    expected[0]['derived'] = key.hex()
                if label != 'derived-only':
                    expected[0]['calls'][-1]['args']['key'] = key.hex()
                if label == 'coherent-false-proof':
                    expected[0]['calls'][0]['accepted'] = False
                self.assertEqual(q['interpreted'], expected)
                block = ref.expected(q)
                self.assertEqual(block['contextCheck'], 'ok')
                attempts = block['resolver']['shielded']['attempts']
                self.assertEqual(attempts[0]['outcome'], outcome, ident)
                self.assertTrue(all(a['outcome'] == 'association' for a in attempts[1:]))

    def test_raw_effects_are_checked_only_after_decode(self):
        cases = [('orchard-identity-epk', 'actions', 4, 'covered'),
                 ('orchard-noncanonical-nf', 'actions', 1, 'association'),
                 ('sapling-identity-epk', 'outputs', 2, 'association')]
        for label, owner, index, outcome in cases:
            positive = 'resolver-sapling-positive' if owner == 'outputs' else 'resolver-shielded-single'
            old = self.result(positive)
            q = self.requests['resolver-' + label]
            result = ref.expected(q)
            self.assertEqual((result['status'], result['contextCheck']), ('ok', 'ok'))
            self.assertEqual(result['resolver']['shielded']['attempts'][0]['outcome'], outcome)
            self.assertEqual(result['resolver']['parent'], old['resolver']['parent'])
            before, after = (bytes.fromhex(self.requests[name]['sourceHex']) for name in (positive, q['id']))
            p = next(p for p in old['occurrences'][1]['shielded']['pools'] if p['status'] == 'projected')
            a, b = map(int, p[owner][0][1][index][:2])
            self.assertEqual((before[:36], before[100:a], before[b:]), (after[:36], after[100:a], after[b:]))
            self.assertNotEqual(old['transactionRoot'], result['transactionRoot'])
            answer, = q['interpreted']
            body = answer['request']['bundle']
            self.assertEqual(answer['request']['scope']['txid'], result['resolver']['rows'][1]['signing']['txid'])
            if index == 1:
                self.assertEqual(body['actions'][0]['nf'], ref.action.PALLAS_Q.to_bytes(32, 'little').hex())
                self.assertEqual(answer['calls'][0]['args']['instances'][0][3], body['actions'][0]['nf'])
            elif owner == 'actions':
                self.assertEqual(body[owner][0]['epk'], '00' * 32)
                self.assertEqual(answer['calls'][0], self.requests[positive]['interpreted'][0]['calls'][0])
            else:
                self.assertEqual(body[owner][0]['epk'], ref.sapling.encode(ref.sapling.IDENTITY))
                self.assertEqual(answer['calls'][2]['args']['instances'][0][2:4], ['00' * 32, '01' + '00' * 31])
            with self.assertRaisesRegex(ref.EvidenceError, '^echo$'):
                ref.expected(dict(q, interpreted=self.requests[positive]['interpreted']))
            malformed = deepcopy(q)
            malformed['interpreted'][0]['calls'][-1]['accepted'] = 1
            with self.assertRaisesRegex(ref.EvidenceError, '^Bool expected$'):
                ref.expected(malformed)

    def test_owner_rows_and_calls_are_not_trusted(self):
        for ident in ('resolver-shielded-single', 'resolver-ironwood-positive', 'resolver-sapling-positive'):
            for column in range(10 if 'sapling' not in ident else 7):
                q = deepcopy(self.requests[ident])
                row = q['interpreted'][0]['calls'][0]['args']['instances'][0]
                row[column] = (int(row[column], 16) ^ 1).to_bytes(32, 'big').hex()
                self.assertEqual(ref.expected(q)['resolver']['shielded']['attempts'][0]['outcome'], 'association')
            q = deepcopy(self.requests[ident])
            q['interpreted'][0]['calls'][0]['args']['proof'] = '00'
            self.assertEqual(ref.expected(q)['resolver']['shielded']['attempts'][0]['outcome'], 'association')

    def test_negative_receipts_retain_their_positions(self):
        positive = self.requests['resolver-shielded-finish']
        for label, job, call in [('first-proof', 0, 0), ('first-binding', 0, -1), ('second-proof', 1, 0)]:
            q = self.requests['resolver-shielded-false-' + label]
            self.assertEqual((q['sourceHex'], q['job']), (positive['sourceHex'], positive['job']))
            supplied = deepcopy(positive['interpreted'])
            supplied[job]['calls'][call]['accepted'] = False
            result = ref.expected(q)
            self.assertEqual(result['contextCheck'], 'ok')
            completion = result['resolver']['shielded']
            self.assertEqual(completion['interpreted'], supplied)
            original, *controls = completion['attempts']
            self.assertEqual(original['outcome'], 'invalid')
            self.assertTrue(all(c['outcome'] == 'association' for c in controls))

    def test_association_precedes_truth_but_not_decoding(self):
        q = deepcopy(self.requests['resolver-shielded-wrong-message'])
        def original():
            return ref.expected(q)['resolver']['shielded']['attempts'][0]['outcome']
        self.assertEqual(original(), 'association')
        q['interpreted'][0]['calls'][0]['accepted'] = False
        self.assertEqual(original(), 'association')
        q['interpreted'][1]['calls'][0]['accepted'] = 'false'
        with self.assertRaisesRegex(ref.EvidenceError, '^Bool expected$'):
            original()
        q = deepcopy(self.requests['resolver-shielded-finish'])
        q['interpreted'][0]['calls'][0]['args']['instances'][0][0] = 'ff' * 32
        self.assertEqual(original(), 'association')

    def test_finished_jobs_use_original_cursors_and_signing_rows(self):
        block = self.result('resolver-shielded-finish')
        self.assertEqual(block['contextCheck'], 'ok')
        proposal = block['resolver']
        completion = proposal['shielded']
        self.assertEqual([(a['name'], a['outcome']) for a in completion['attempts']],
                         [('original', 'covered')] + [(name, 'association') for name in
                          ('missing', 'foreign-job', 'wrong-ordinal', 'duplicate', 'reordered')])
        first, second = completion['interpreted']
        self.assertEqual(first['request']['bundle']['proof'], second['request']['bundle']['proof'])
        self.assertNotEqual(first['request']['scope']['txid'], second['request']['scope']['txid'])
        for i, answer in enumerate((first, second), 1):
            scope = answer['request']['scope']
            self.assertEqual(scope['ordinal'], str(i))
            self.assertEqual(scope['source'], list(map(str, block['occurrences'][i]['span'])))
            self.assertEqual(scope['txid'], proposal['rows'][i]['signing']['txid'])
            self.assertEqual([call['role'] for call in answer['calls']],
                             ['aggregateProof', 'actionSignature', 'binding'])
        q = deepcopy(self.requests['resolver-shielded-finish'])
        q['interpreted'].reverse()
        with self.assertRaisesRegex(ref.EvidenceError, '^echo$'):
            ref.expected(q)

    def test_framing_precedence(self):
        expected = {
            'count-budget': ('wire', 'countBudget'),
            'infeasible-count': ('wire', 'block'),
            'infeasible-count-low-budget': ('wire', 'block'),
            'zero-count-computed': ('plan', 'empty'),
            'zero-count-exact-suffix': ('wire', 'block'),
            'prefix-computed-malformed': ('request', 'prefix'),
            'unsupported-then-truncated': ('wire', 'transaction'),
            'unsupported-then-bad-payload': ('v7', 'unsupported'),
        }
        for ident, (kind, code) in expected.items():
            error = self.result(ident)['error']
            self.assertEqual((error['kind'], error['code']), (kind, code), ident)
        empty = self.result('zero-count-framing')
        prefix = self.result('zero-count-prefix-suffix')
        self.assertEqual((empty['status'], empty['count']), ('ok', 0))
        self.assertEqual((prefix['status'], prefix['count']), ('ok', 0))
        self.assertEqual(prefix['span'][1] + 1, self.requests['zero-count-prefix-suffix']['limit'])

    def test_sha_interpretation_is_exact(self):
        q = self.requests['all-grammars']
        rows = ref.sha_rows(q)
        self.assertTrue(rows)
        self.assertEqual(len(rows), len({r['input'] for r in rows}))
        for row in rows:
            self.assertEqual(hashlib.sha256(bytes.fromhex(row['input'])).hexdigest(), row['digest'])
        self.assertEqual(ref.sha_rows(self.requests['opaque-unsupported']), [])


if __name__ == '__main__':
    unittest.main()
