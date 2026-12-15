import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
import script_vm_reference as ref


class ScriptVMReference(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = ref.cases()
        cls.rows = {case['id']: ref.expected(case) for case in cls.cases}

    def test_inventory(self):
        ids = [case['id'] for case in self.cases]
        self.assertEqual(len(ids), len(set(ids)))
        for name, members in ref.families().items():
            with self.subTest(family=name):
                self.assertTrue(members)
                self.assertEqual(len(members), len(set(members)))
                self.assertTrue(set(members) <= set(ids))
        self.assertEqual(set(ids), {id for members in ref.families().values() for id in members})

    def test_fixed_source_witnesses(self):
        outcomes = {
            'empty-programs': 'falseTop', 'simple-true': 'ok', 'simple-false': 'falseTop',
            'push-opcode-byte-data': 'ok', 'nonminimal-push': 'ok',
            'push-520': 'ok', 'push-521': 'elementSize', 'push-521-skipped': 'elementSize',
            'script-10001': 'scriptSize', 'opcount-201': 'ok', 'opcount-202': 'opCount',
            'stack-1000': 'ok', 'stack-1001': 'stackSize', 'negative-zero': 'ok',
            'numeric-overflow-produced': 'ok', 'numeric-overflow-consumed': 'numeric',
            'numeric-nonminimal': 'ok', 'numeric-five-byte': 'numeric', 'alt-resets': 'underflow',
            'unbalanced-if': 'conditional', 'skipped-invalid': 'ok', 'skipped-reserved': 'ok',
            'skipped-verif': 'invalid', 'skipped-disabled': 'disabled', 'skipped-malformed': 'malformed',
            'early-failure-no-hash': 'verify', 'hash-before-malformed': 'malformed',
            'p2sh-redeem-true': 'ok', 'p2sh-redeem-false': 'falseTop',
            'p2sh-small-integer-is-code': 'malformed', 'p2sh-saved-stack': 'ok',
            'p2sh-outer-false': 'falseTop', 'p2sh-not-push-only': 'pushOnly',
            'p2sh-near-template': 'ok', 'non-p2sh-non-push-only': 'ok',
            'cltv-equal': 'ok', 'cltv-exceeds': 'lockTime', 'cltv-final': 'lockTime',
            'cltv-negative': 'lockTime', 'cltv-type': 'lockTime', 'cltv-time-equal': 'ok',
            'cltv-five-byte': 'ok', 'cltv-six-byte': 'numeric', 'nop3-not-csv': 'ok',
            'checksig-empty': 'ok', 'checksig-bad-der-fatal-not': 'der',
            'checksig-false-not': 'ok', 'checksigverify-true': 'ok', 'checksigverify-false': 'verify',
            'sighash-04': 'hashType', 'sighash-single-missing': 'single',
            'sighash-bad-key-before-tag': 'ok', 'sighash-last-unlock-byte-different': 'ok',
            'multisig-zero': 'ok', 'multisig-missing-dummy': 'underflow',
            'multisig-missing-dummy-before-trial': 'underflow', 'multisig-extra-key-cost': 'opCount',
            'multisig-ordered-false-true': 'ok', 'multisig-short-circuit': 'ok',
            'multisig-repeated-signatures': 'ok', 'multisig-verify': 'ok',
            'multisig-key-count': 'keyCount', 'multisig-signature-count': 'signatureCount',
            'two-signature-operations': 'ok',
        }
        for id, status in outcomes.items():
            with self.subTest(id=id): self.assertEqual(self.rows[id]['status'], status)
        for tag in ('01', '02', '03', '81', '82', '83'):
            self.assertEqual(self.rows['sighash-' + tag]['status'], 'ok')
        for id in ('negative-r', 'zero-r-length', 'excess-r-padding', 'negative-s', 'length'):
            self.assertEqual(self.rows['der-' + id]['status'], 'der')

    def test_index_arity_precedes_width(self):
        for op in ('pick', 'roll'):
            for case, status in (('empty', 'underflow'), ('singleton', 'underflow'),
                                 ('wide-singleton', 'underflow'), ('wide', 'numeric'),
                                 ('negative', 'underflow'), ('out-of-range', 'underflow'), ('select', 'ok')):
                with self.subTest(op=op, case=case):
                    name = f'numeric-{op}-{case}'
                    self.assertEqual(self.rows[name], dict(id=name, status=status, events=[]))

    def test_hand_derived_traces(self):
        self.assertEqual(self.rows['early-failure-no-hash']['events'], [])
        event, = self.rows['hash-before-malformed']['events']
        self.assertEqual((event['kind'], event['phase'], event['pc'], event['ordinal'], event['algorithm'], event['input'], event['output']),
                         ('hash', 'lock', 1, 1, 'sha256', '',
                          'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'))
        events = self.rows['multisig-ordered-false-true']['events']
        self.assertEqual([e['kind'] for e in events], ['attempt', 'verify', 'attempt', 'verify'])
        self.assertEqual([(e['signatureIndex'], e['keyIndex']) for e in events], [(0, 0), (0, 0), (0, 1), (0, 1)])
        self.assertEqual([e['result'] for e in events if e['kind'] == 'verify'], [False, True])
        self.assertEqual(len(self.rows['multisig-short-circuit']['events']), 2)
        self.assertEqual(self.rows['multisig-missing-dummy-before-trial']['events'], [])
        self.assertEqual([e['phase'] for e in self.rows['p2sh-redeem-true']['events']], ['lock'])
        self.assertEqual(self.rows['sighash-04']['events'][0]['kind'], 'attempt')
        self.assertEqual(len(self.rows['sighash-04']['events']), 1)
        self.assertEqual(self.rows['sighash-last-unlock-byte-different']['events'][1]['tag'], 1)


if __name__ == '__main__':
    unittest.main()
