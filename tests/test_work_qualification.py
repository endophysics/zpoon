from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from branch_reference import MAPS
from work_histories import best, compare_rows, compare_work


class WorkQualification(unittest.TestCase):
    def test_equal_work_uses_first_leaf(self):
        rows = [dict(rank=r, work=str(1 << 257), status='checked') for r in (11, 4)]
        rows.extend([dict(rank=2, work=str(1 << 258), status='horizon'),
                     dict(rank=1, work='1', status='checked')])
        self.assertEqual(best(rows), 4)
        self.assertEqual(best(reversed(rows)), 4)
        rows[-1]['work'] = str((1 << 257) + 1)
        self.assertEqual(best(rows), 1)

    def test_invalid_target_cannot_score(self):
        state = {'snapshot': [{'state': dict(height=1, tip='a', chainWork='1')}]}
        with self.assertRaisesRegex(ValueError, 'zero'):
            compare_work(state, [0x220000ff, 0], 'a')

    def test_changed_coin_same_key(self):
        maps = {name: [] for name in MAPS}
        maps['utxos'] = [[['ab', 1], dict(value=7, originHeight=31)]]
        expected = dict(state=dict(snapshot=[], modern={}, saplingActive=True, profile={},
                                   maps=maps, headerWork=[1], nsmRaw=2))
        changed = deepcopy(expected)
        changed['state']['maps']['utxos'][0][1]['value'] = 8
        with self.assertRaisesRegex(ValueError, 'complete state'):
            compare_rows('unchanged key', changed, expected)

    def test_missing_eligible_candidate(self):
        checked = [dict(rank=r, work=str(r), status='checked') for r in (4, 3)]
        with self.assertRaisesRegex(ValueError, 'checked inventory'):
            compare_rows('omission', dict(checked=checked[1:]), dict(checked=checked))

    def test_stale_ticket_retains_original(self):
        expected = dict(status='stale', generation=13, revision=3, tip='a', work='109')
        for change in (dict(tip='b'), dict(work='108'), dict(generation=12), dict(status='published')):
            with self.subTest(change=change), self.assertRaises(ValueError):
                compare_rows('stale', expected | change, expected)


if __name__ == '__main__':
    unittest.main()
