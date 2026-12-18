"""Independent controls for the V7 legacy qualification reference."""
import hashlib
import sys
import unittest
from copy import deepcopy
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import typed_coin_reference as coins
import v7_legacy_cases as corpus
import v7_legacy_reference as ref


class LegacyReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rows = corpus.cases()
        cls.requests = {name:q for name, _, q in rows}
        if len(cls.requests) != len(rows): raise AssertionError('duplicate IDs')
        cls.results = {name:ref.expected(q) for name, q in cls.requests.items()}

    def test_checksig_exact_trace(self):
        record, = self.results['legacy-checksig']['coverage']
        unlock, lock = bytes.fromhex(record['unlock']), bytes.fromhex(record['lock'])
        sig = unlock[1:]; key = lock[1:34]
        site = {'phase':'lock', 'program':lock.hex(), 'pc':34, 'opcode':172, 'ordinal':1,
                'signatureIndex':0, 'keyIndex':0, 'operand':sig.hex(), 'key':key.hex()}
        self.assertEqual(record['events'], [dict(kind='attempt', **site),
            dict(kind='verify', **site, der=sig[:-1].hex(), tag=1,
                 digest=record['message'], result=True)])
        self.assertTrue(ref.verify(key, sig[:-1], bytes.fromhex(record['message'])))
        self.assertFalse(ref.verify(key, sig[:-1], bytes(32)))

    def test_redeem_trace_and_multisig_order(self):
        record, = self.results['legacy-p2sh']['coverage']
        self.assertEqual([x['kind'] for x in record['events']], ['hash','attempt','verify'])
        h, a, v = record['events']
        self.assertEqual((h['phase'],h['pc'],h['opcode'],h['ordinal'],h['algorithm']), ('lock',0,169,0,'hash160'))
        self.assertEqual(h['output'],hashlib.new('ripemd160',hashlib.sha256(bytes.fromhex(h['input'])).digest()).hexdigest())
        self.assertEqual((a['phase'],a['pc'],a['ordinal']), ('redeem',34,1))
        self.assertTrue(v['result'])
        failed, = self.results['legacy-p2sh-false']['attempts']
        self.assertEqual(failed['outcome'], 'falseTop')
        self.assertEqual([e['kind'] for e in failed['events']], ['hash','attempt','verify'])
        self.assertEqual(failed['events'][-1]['phase'], 'redeem')
        self.assertFalse(failed['events'][-1]['result'])
        record, = self.results['legacy-multisig-later-key']['coverage']
        unlock = bytes.fromhex(record['unlock'])
        sig = unlock[2:]
        program = bytes.fromhex(record['lock'])
        common = {'phase':'lock','program':program.hex(),'pc':70,'opcode':174,'ordinal':4,
                  'signatureIndex':0,'operand':sig.hex()}
        expected = []
        for i, key, answer in ((0,ref.public_key('b'),False),(1,ref.public_key('a'),True)):
            candidate = dict(common, keyIndex=i, key=key.hex())
            expected.append(dict(kind='attempt', **candidate))
            expected.append(dict(kind='verify', **candidate, der=sig[:-1].hex(), tag=1,
                                 digest=record['message'],result=answer))
        self.assertEqual(record['events'],expected)

    def test_operand_inventory_and_nonoperands(self):
        for name in ['legacy-suffix-02','legacy-suffix-03','legacy-suffix-81','legacy-suffix-82',
                     'legacy-suffix-83','legacy-untried-operand','legacy-invalid-key-not',
                     'legacy-false-trial-not','legacy-checksigverify-suffix','legacy-multisigverify-suffix']:
            with self.subTest(name=name):
                result = self.results[name]
                self.assertEqual(result['error'], 'script')
                self.assertEqual(result['attempts'][-1]['outcome'], 'hashType')
                self.assertEqual(result['attempts'][-1]['events'], [])
        for name in ['legacy-empty-signature','legacy-arbitrary-dummy','legacy-skipped-data', 'legacy-untried-nonder',
                     'legacy-false-trial-not-valid','legacy-invalid-key-not-valid',
                     'legacy-uncompressed-key','legacy-hybrid-key','legacy-high-s','legacy-nonminimal-push']:
            self.assertEqual(self.results[name]['scope'], 'conditional-legacy', name)
        for name in ('legacy-skipped-data', 'legacy-unused-push', 'legacy-no-signature'):
            record, = self.results[name]['coverage']
            self.assertEqual((record['outcome'], record['events']), ('ok', []))
        self.assertEqual(self.results['legacy-pq-only']['coverage'], [])
        self.assertEqual(self.results['legacy-absent-locktime']['coverage'], [])
        empty, = self.results['legacy-empty-signature']['coverage']
        self.assertEqual([x['kind'] for x in empty['events']], ['attempt'])
        self.assertEqual(self.results['legacy-bad-der']['attempts'][0]['outcome'],'der')
        self.assertEqual(self.results['legacy-der-suffix-precedence']['attempts'][0]['outcome'],'hashType')
        high, = self.results['legacy-high-s']['coverage']
        sig = bytes.fromhex(high['events'][-1]['der'])
        rlen = sig[3]
        self.assertGreater(int.from_bytes(sig[6+rlen:],'big'), ref.N//2)
        self.assertTrue(high['events'][-1]['result'])

    def test_indices_context_and_real_verification(self):
        records = self.results['legacy-two-signed-inputs']['coverage']
        self.assertEqual([r['index'] for r in records], [0,1])
        self.assertNotEqual(records[0]['message'],records[1]['message'])
        self.assertTrue(all(r['events'][-1]['result'] for r in records))
        distinct = self.results['legacy-two-distinct-signed']['coverage']
        self.assertEqual([r['index'] for r in distinct], [0,1])
        self.assertNotEqual(distinct[0]['lock'],distinct[1]['lock'])
        self.assertTrue(all(r['events'][-1]['result'] for r in distinct))
        p2sh = self.results['legacy-two-inputs-p2sh']['coverage']
        self.assertEqual([r['index'] for r in p2sh], [0,1])
        self.assertEqual(p2sh[0]['unlock'],p2sh[1]['unlock'])
        a, = self.results['legacy-mixed-pq']['coverage']
        b, = self.results['legacy-mixed-pq-changed']['coverage']
        self.assertNotEqual(a['message'],b['message'])
        self.assertTrue(a['events'][-1]['result'] and b['events'][-1]['result'])

    def test_first_failure_is_the_last_reached_input(self):
        healthy = self.results['legacy-prefix-retry']
        self.assertEqual([r['index'] for r in healthy['coverage']], [0, 1, 2])
        for i, position in enumerate(('first', 'middle', 'last')):
            result = self.results['legacy-prefix-' + position]
            self.assertEqual(set(result), {'id', 'parent', 'error', 'attempts'})
            self.assertEqual(result['error'], 'script')
            self.assertEqual(result['parent'], healthy['parent'])
            self.assertEqual(result['attempts'][:-1], healthy['coverage'][:i])
            failed = result['attempts'][-1]
            self.assertEqual((failed['occurrence'], failed['index'], failed['outcome']), (1, i, 'falseTop'))
            self.assertEqual(failed['message'], healthy['coverage'][i]['message'])
            self.assertIs(failed['events'][-1]['result'], False)
            self.assertIs(healthy['coverage'][i]['events'][-1]['result'], True)
        a, b = self.results['legacy-equal-zero']['coverage']
        self.assertEqual((a['index'], b['index']), (0, 1))
        self.assertEqual((a['lock'], a['unlock'], a['events']), (b['lock'], b['unlock'], []))
        self.assertEqual(b['events'], [])

    def test_rejections_and_recovery(self):
        for name, error in {'legacy-unsupported-metadata':'metadata', 'legacy-wrong-outpoint':'missing',
                            'legacy-wrong-kind':'kind', 'legacy-stale-row':'parent',
                            'legacy-branch-mismatch':'branch', 'legacy-foreign-branch':'epoch'}.items():
            self.assertEqual(self.results[name]['error'],error,name)
        foreign = self.requests['legacy-foreign-branch']
        spend = coins.expected(foreign)['rows'][1]
        _, _, _, _, _, body = coins._frame(foreign, foreign['transactions'][1])
        unlock = bytes.fromhex(body['inputs'][0]['auth']['scriptSig'][2])
        signature = unlock[1:]
        lock = bytes.fromhex(spend['spent'][0]['script'])
        message = bytes.fromhex(spend['signing']['signatures'][0]['digest'])
        self.assertEqual((unlock[0], signature[-1]), (len(signature), 1))
        self.assertTrue(ref.verify(lock[1:34], signature[:-1], message))
        self.assertNotEqual(message.hex(), self.results['legacy-checksig']['coverage'][0]['message'])
        for name in ['legacy-wrong-amount','legacy-wrong-script','legacy-wrong-signature']:
            self.assertEqual(self.results[name]['attempts'][-1]['outcome'], 'falseTop', name)
        for name in ['legacy-locktime-fail','legacy-final-sequence','legacy-locktime-type']:
            self.assertEqual(self.results[name]['attempts'][-1]['outcome'],'lockTime',name)
        self.assertEqual(self.results['legacy-locktime-time']['scope'],'conditional-legacy')
        late = self.results['legacy-late-failure']
        self.assertEqual([r['outcome'] for r in late['attempts']], ['ok','falseTop'])
        self.assertEqual(self.results['legacy-retry']['scope'],'conditional-legacy')
        self.assertEqual(self.results['legacy-retry']['parent'], late['parent'])
        self.assertEqual([r['events'][-1]['result'] for r in late['attempts']], [True, False])
        self.assertEqual([r['events'][-1]['result'] for r in self.results['legacy-retry']['coverage']], [True, True])
        self.assertEqual(late['parent']['entries'],self.requests['legacy-late-failure']['entries'])

    def test_normalizes_caller_selection(self):
        for label in ('one', 'demand'):
            self.assertEqual(self.results['legacy-filter-'+label]['coverage'], self.results['legacy-retry']['coverage'])
        self.assertEqual(self.results['legacy-unselected-metadata']['error'], 'metadata')
        q = deepcopy(self.requests['legacy-checksig'])
        q['transactions'][1]['selection'] = {'type':0,'variant':0,'kind':'legacy','index':99}
        self.assertEqual(ref.expected(q),self.results['legacy-checksig'])
        normalized = deepcopy(q)
        normalized['transactions'][1]['selection'] = None
        self.assertEqual(ref.expected(q)['proposal'],coins.expected(normalized))

    def test_hash_instruction_event(self):
        r, = self.results['legacy-hash-op']['coverage']
        e, = r['events']
        self.assertEqual(e, {'kind':'hash','phase':'lock','program':r['lock'],
            'pc':4,'opcode':168,'ordinal':1,'algorithm':'sha256','input':'616263',
            'output':hashlib.sha256(b'abc').hexdigest()})


if __name__ == '__main__':
    unittest.main()
