"""Finite comparator cases: H422/tx1 values, abbreviated distinct public fields."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from lifecycle_controls import QualificationError, installed, revision


class LifecycleControls(unittest.TestCase):
    def setUp(self):
        self.original = [['acc38c5e', '1ab755ed'], ['aae890e1', '7ac57843']]
        self.values = [[0, 26041667], [52083334, 0]]
        self.rows = [dict(old=old, new=new, nullifier=nf, rho=nf, cmx=cmx)
                     for (old, new), (nf, cmx) in zip(self.values, self.original, strict=True)]
        self.observed = dict(actions=[
            dict(pool='orchard', bundleBalance=26041667,
                 source=dict(height=422, transactionIndex=1, actionIndex=i, nullifier=nf, commitment=cmx))
            for i, (nf, cmx) in enumerate(self.original)],
            monetary={'orchard': dict(parent=221354168, contribution=-26041667, installed=195312501)})

    def compare(self):
        return installed(self.rows, self.observed, self.original, self.values)

    def test_ordered_waiver_and_spend(self):
        self.assertEqual(self.compare(), 26041667)
        self.rows.pop(0)
        with self.assertRaises(QualificationError):
            self.compare()

    def test_same_total_cannot_select_another_row(self):
        for row, (old, new) in zip(self.rows, reversed(self.values), strict=True):
            row.update(old=old, new=new)
        with self.assertRaises(QualificationError):
            self.compare()

    def test_mutating_both_readbacks_still_requires_original(self):
        self.observed['actions'][0]['source']['nullifier'] = self.original[1][0]
        self.rows[0].update(nullifier=self.original[1][0], rho=self.original[1][0])
        with self.assertRaises(QualificationError):
            self.compare()

    def test_bundle_once_and_owning_coordinate(self):
        self.observed['monetary']['orchard'].update(contribution=-52083334, installed=169270834)
        with self.assertRaises(QualificationError):
            self.compare()

    def test_revision_and_pool_boundaries(self):
        active = dict(nu5=108, nu6_2=412, nu6_3=420)
        self.assertEqual(revision('orchard', 411, active), 'insecurePreNu62')
        self.assertEqual(revision('orchard', 412, active), 'fixedPostNu62')
        with self.assertRaises(ValueError):
            revision('ironwood', 419, active)
        for pool in ('orchard', 'ironwood'):
            self.assertEqual(revision(pool, 420, active), 'postNu63')


if __name__ == '__main__':
    unittest.main()
