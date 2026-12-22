import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import historical_script_reference as ref


class HistoricalReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = ref.cases()
        cls.by_id = {r['id']: r for r in cls.rows}

    def test_inventory_and_json(self):
        self.assertEqual(len(self.rows), len(self.by_id))
        json.dumps(self.rows)
        frozen = json.loads((Path(__file__).parent / 'historical_script_cases.json').read_text())
        self.assertEqual(list(ref.FORMATS), frozen['formats'])
        self.assertEqual(list(ref.MODES), frozen['modesPerFormat'])
        self.assertTrue(set(frozen['raw']) <= {r['case'] for r in self.rows if r['family'] == 'raw'})
        self.assertEqual(set(frozen['execution']), set(ref.EXECUTION))
        for fmt in ref.FORMATS:
            self.assertEqual({r['case'] for r in self.rows if r['family'] == 'mode' and r['format'] == fmt},
                             {str(x) for x in ref.MODES})
            self.assertTrue({str(x) for x in ref.MODES} <=
                            {r['case'] for r in self.rows if r['family'] == 'raw' and r['format'] == fmt})
            self.assertTrue(all(r['valid'] for r in self.rows if r['family'] == 'mode' and r['format'] == fmt))
        self.assertEqual({r['case'] for r in self.rows if r['family'] == 'execution'}, set(ref.EXECUTION))
        self.assertTrue(self.by_id['execution-v4-p2pkh-later-branch']['valid'])

    def test_ecdsa_known_algebraic_vector(self):
        message = (1).to_bytes(32, 'big')
        r = ref.G[0] % ref.N
        s = (1 + r) % ref.N
        body = ref.derint(r) + ref.derint(s)
        signature = b'\x30' + bytes([len(body)]) + body + b'\x01'
        self.assertTrue(ref.verify(message, signature, ref.pub(1)))
        self.assertFalse(ref.verify((2).to_bytes(32, 'big'), signature, ref.pub(1)))
        self.assertTrue(ref.verify(message, ref.sign(message, 1, 1), ref.pub(1)))

    def test_signing_controls(self):
        good = ('p2pkh', 'redeem', 'multisig-retry', 'nonzero-dummy', 'stack-produced', 'invalid-key',
                'skipped', 'pushed-separator', 'cltv-active', 'no-calls', 'two-checks', 'repeated-occurrences')
        bad = ('wrong-outer', 'multisig-short', 'empty', 'bad-der-before-key',
               'disabled-inactive', 'malformed-push', 'numeric-limit', 'stack-limit', 'cltv-final',
               'later-input-failure', 'wrong-signed-message')
        for fmt in ref.FORMATS:
            for name in good:
                with self.subTest(fmt=fmt, case=name): self.assertTrue(self.by_id[f'execution-{fmt}-{name}']['valid'])
            for name in bad:
                with self.subTest(fmt=fmt, case=name): self.assertFalse(self.by_id[f'execution-{fmt}-{name}']['valid'])
            retry = self.by_id[f'execution-{fmt}-multisig-retry']['inputs'][0]['events']
            self.assertEqual([x['result'] for x in retry if x['kind'] == 'verify'], [False, True])
            invalid = self.by_id[f'execution-{fmt}-invalid-key']['inputs'][0]['events']
            self.assertEqual([x['kind'] for x in invalid], ['attempt'])
            wrong = self.by_id[f'execution-{fmt}-wrong-signed-message']['inputs'][0]['events']
            self.assertEqual([x['result'] for x in wrong if x['kind'] == 'verify'], [False])
            self.assertEqual([x['result'] for x in self.by_id[f'execution-{fmt}-two-checks']['inputs'][0]['events']
                              if x['kind'] == 'verify'], [True, True])
            later = self.by_id[f'execution-{fmt}-later-input-failure']['inputs']
            self.assertEqual([x['status'] for x in later], ['ok', 'falseTop'])
            missing = 'missing-single-zip-verify' if fmt in ('v3', 'v4') else 'missing-single-false-not'
            self.assertTrue(self.by_id[f'execution-{fmt}-{missing}']['valid'])

    def test_legacy_and_zip_noninterference(self):
        for fmt in ref.FORMATS:
            baseline = ref.transaction(fmt, scripts=(b'\x51', b'\x52'), join=fmt != 'v1')
            def digest(raw=baseline, target=1, script=b'\x51', amount=3210, tag=1, branch=None):
                return ref.raw_digest(fmt, raw, target, script, amount, tag, ref.BRANCHES.get(fmt, 0) if branch is None else branch)
            before = digest()
            self.assertEqual(before, digest(raw=ref.transaction(fmt, scripts=(b'\x53', b'\x52'), join=fmt != 'v1')))
            if fmt != 'v1':
                for variant in (1, 2):
                    self.assertNotEqual(before[0], digest(raw=ref.transaction(fmt, scripts=(b'\x51', b'\x52'), join=True, join_variant=variant))[0])
                self.assertEqual(before, digest(raw=ref.transaction(fmt, scripts=(b'\x51', b'\x52'), join=True, join_variant=3)))
            if fmt in ('v3', 'v4'):
                self.assertNotEqual(before[0], digest(amount=9999)[0])
                self.assertEqual(before[0], digest(branch=123)[0])
                self.assertNotEqual(before[1], digest(branch=123)[1])
            else:
                self.assertEqual(before, digest(amount=9999, branch=123))
            self.assertNotEqual(digest(tag=1)[0], digest(tag=33)[0])
            self.assertNotEqual(digest(script=b'\x51')[0], digest(script=b'\x52')[0])
            self.assertEqual(digest(target=None, script=b'\x51')[0], digest(target=None, script=b'\x52')[0])
            changed_sequence = ref.transaction(fmt, scripts=(b'\x51', b'\x52'), join=fmt != 'v1', sequences=[123, 0xfffffffd])
            self.assertEqual(digest(tag=2)[0], digest(raw=changed_sequence, tag=2)[0])
            self.assertNotEqual(digest(tag=1)[0], digest(raw=changed_sequence, tag=1)[0])
            changed_prevout = ref.transaction(fmt, scripts=(b'\x51', b'\x52'), join=fmt != 'v1',
                                              outpoints=[b'\x09' * 32 + ref.le(0), b'\x02' * 32 + ref.le(1)])
            self.assertEqual(digest(tag=129)[0], digest(raw=changed_prevout, tag=129)[0])
            self.assertNotEqual(digest(tag=1)[0], digest(raw=changed_prevout, tag=1)[0])
            self.assertNotEqual(digest(tag=3)[0], digest(tag=1)[0])
            if fmt not in ('v3', 'v4'):
                self.assertIn('ff' * 8 + '00', digest(tag=3)[0])
                self.assertEqual(ref.raw_digest(fmt, baseline, None, b'', 0, 3, 0)[2], 'missing-single')

    def test_literal_and_errors(self):
        for fmt, name in [('v3', 'zip143-literal'), ('v4', 'zip243-literal')]:
            self.assertIsNone(self.by_id[f'raw-{fmt}-{name}']['error'])
        for fmt in ref.FORMATS:
            self.assertEqual(self.by_id[f'raw-{fmt}-invalid-index']['error'], 'invalid-index')
            if fmt not in ('v3', 'v4'):
                self.assertEqual(self.by_id[f'raw-{fmt}-sentinel-acp-domain']['error'], 'sentinel-acp-domain')
                self.assertEqual(self.by_id[f'raw-{fmt}-missing-single-sprout']['error'], 'missing-single')


if __name__ == '__main__': unittest.main()
