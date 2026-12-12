import copy
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
import script_sigops_reference as ref


class ScriptSigopsReference(unittest.TestCase):
    def setUp(self):
        self.cases = ref.cases()
        self.rows = [ref.expected(case) for case in self.cases]
        self.by_id = {row['id']: row for row in self.rows}

    def test_literal_source_witnesses(self):
        self.assertEqual(self.by_id['all-sigops']['legacy'], 42)
        self.assertEqual(self.by_id['pushed-sigops']['legacy'], 0)
        self.assertEqual(self.by_id['unexecuted-branch']['legacy'], 21)
        self.assertEqual((self.by_id['accurate-small']['legacy'], self.by_id['accurate-small']['accurate']), (20, 3))
        self.assertEqual(self.by_id['nonminimal-numeric']['accurate'], 20)
        self.assertEqual((self.by_id['malformed-prefix']['cursor'], self.by_id['malformed-prefix']['complete'], self.by_id['malformed-prefix']['legacy']), (1, False, 1))
        self.assertEqual(self.by_id['redeem-multisig']['redeem'], {'start': 1, 'stop': 3, 'count': 3})
        self.assertEqual(self.by_id['reserved-before-redeem']['redeem'], {'start': 2, 'stop': 3, 'count': 1})
        self.assertEqual(self.by_id['small-final']['redeem'], {'start': 1, 'stop': 1, 'count': 0})
        self.assertEqual(self.by_id['over-520-redeem']['redeem']['count'], 521)
        self.assertIsNone(self.by_id['near-p2sh-pushdata']['redeem'])

    def test_inventory_and_zero_execution_rejected(self):
        ref.check_candidate(self.cases, self.rows)
        for rows in ([], self.rows[:-1], self.rows[:-1] + [self.rows[0]],
                     self.rows[:-1] + [dict(self.rows[-1], id='substituted')]):
            with self.assertRaises(AssertionError):
                ref.check_candidate(self.cases, rows)
        with self.assertRaises(AssertionError):
            ref.check_inventory(self.cases[:-1])
        changed = copy.deepcopy(self.cases)
        changed[0]['script'] = 'ac'
        with self.assertRaises(AssertionError):
            ref.check_inventory(changed)

    def test_evidence_omissions(self):
        # Synthetic rows exercise the consumer only; they are not native evidence.
        native = []
        for row in self.rows:
            n = (row['redeem'] or {}).get('count', 0)
            if row['id'] in {'reserved-before-redeem', 'over-520-redeem'}:
                n = 0
            native.append(dict(id=row['id'], legacy=row['legacy'], legacy_error=None, p2sh=n))
        evidence = dict(input_sha256=ref.INPUT_SHA256, cases=self.cases, expected=self.rows,
                        candidate=self.rows, native=native)
        ref.check_evidence(evidence)
        for key in ('cases', 'expected', 'candidate', 'native'):
            bad = copy.deepcopy(evidence)
            bad[key] = bad[key][:-1]
            with self.subTest(key=key), self.assertRaises(AssertionError):
                ref.check_evidence(bad)

    def test_faults_against_unchanged_oracle(self):
        # Each altered observation must be rejected independently.
        mutations = [
            ('pushed-sigops', 'legacy', 2),
            ('accurate-small', 'accurate', 20),
            ('malformed-prefix', 'legacy', 0),
            ('small-final', 'redeem', {'start': 1, 'stop': 2, 'count': 0}),
            ('near-p2sh-pushdata', 'redeem', {'start': 1, 'stop': 2, 'count': 1}),
            ('reserved-before-redeem', 'redeem', None),
            ('redeem-multisig', 'redeem', {'start': 1, 'stop': 3, 'count': 20}),
        ]
        for id, field, value in mutations:
            with self.subTest(id=id, field=field):
                rows = copy.deepcopy(self.rows)
                next(row for row in rows if row['id'] == id)[field] = value
                with self.assertRaises(AssertionError):
                    ref.check_candidate(self.cases, rows)

    def test_required_qualification_inventory(self):
        import script_sigops_qualification as gate
        rows = [dict(id=name, executions=n) for name, n in gate.inventory().items()]
        totals = {'sigops-' + name: n for name, n in
                  dict(source=37, zebra=37, zcashd=74, context=1, consumer=4, mutations=13,
                       wire=18, evidence=32, legacy=7).items()}
        gate.require_inventory(rows, totals)
        for i in range(len(rows)):
            for change in ([], [rows[(i+1) % len(rows)]], [dict(rows[i], id='other')], [dict(rows[i], executions=0)]):
                with self.assertRaises(ValueError):
                    gate.require_inventory(rows[:i] + change + rows[i+1:], totals)
        for family in totals:
            with self.assertRaises(ValueError):
                gate.require_inventory(rows, {**totals, family: 0})

    def test_weakened_predicate_and_coupled_execution(self):
        # The mutant accepts an extra byte after the P2SH template.  The
        # predicate and executor agree with each other, but not the source
        # witness.  This exercises the check rather than a build failure.
        unlock = bytes.fromhex('01ac')
        lock = ref.P2SH + b'\x00'

        def weak_predicate(lock):
            return len(lock) >= 23 and lock[:2] == b'\xa9\x14' and lock[22] == 0x87

        def coupled_executor(unlock, lock):
            if not weak_predicate(lock):
                return None
            ins, _, complete = ref.scan(unlock)
            if not complete or not ins:
                return None
            last = ins[-1]
            start, stop = last['payloadStart'], last['payloadStop']
            return dict(start=start, stop=stop, count=ref.count(unlock[start:stop], True))

        self.assertTrue(weak_predicate(lock))
        self.assertEqual(coupled_executor(unlock, lock), {'start': 1, 'stop': 2, 'count': 1})
        self.assertIsNone(ref.redeem(unlock, lock))
        # Substitute the coupled observation for a frozen near-template case:
        # the independent expected observation still rejects it.
        rows = copy.deepcopy(self.rows)
        next(row for row in rows if row['id'] == 'near-p2sh-extra')['redeem'] = coupled_executor(unlock, lock)
        with self.assertRaises(AssertionError):
            ref.check_candidate(self.cases, rows)


if __name__ == '__main__':
    unittest.main()
