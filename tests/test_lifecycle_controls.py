"""Bounded lifecycle assignment and native transcript controls."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from lifecycle_controls import QualificationError, installed, revision
from lifecycle_history import CompressionError, DOMAIN, ZERO, check_note_tree
from shielded_witness_history import put_rows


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


class NativeResults(unittest.TestCase):
    # Captured SDK outputs for two distinct ordered keys at H424. The native
    # responses, including repeated calls, are edited independently below.
    empty = '02' + '00' * 31
    table = [
        [0, empty, empty, 'd1ab2507c809c2713c000f525e9fbdcb06c958384e51b9cc7f792dde6c97f411'],
        [0, '1ab755ed4ee9966938cdaa4b97c7bf8d1fc7332139225a27a2b31e641c8dfe3b',
         '7ac57843a895352d7b8d316163858c852550b7f2717a988c1e35370e8d43fd32',
         'e4dfbf12d9b3e180fc9f55e4528c251cd75b8ebc5d2e1427b7887613d79c7933'],
    ]

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        block = SimpleNamespace(block_hash='11' * 32, parent_hash='22' * 32, raw_sha256='33' * 32)
        self.inputs = SimpleNamespace(originals=[block], forks={})
        self.steps = ['install-424', 'candidate-424', 'restore-canonical-funding']
        put_rows(self.out/'steps.jsonl', [dict(actor='branch', label=self.steps[0]),
                                        dict(actor='sdk', label=self.steps[1]),
                                        dict(actor='branch', label=self.steps[1]),
                                        dict(actor='branch', label=self.steps[2])])
        self.sdk = [dict(table=[row.copy() for row in self.table])]
        self.requests = []
        for i, (level, left, right, _) in enumerate(self.table):
            a, b = (int.from_bytes(bytes.fromhex(value), 'little') for value in (left, right))
            self.requests.append(dict(candidate=block.block_hash, parent=block.parent_hash, rawSha256=block.raw_sha256,
                                      domain=DOMAIN, level=level, left=left, right=right,
                                      message=(level | (a << 10) | (b << 265)).to_bytes(65, 'little').hex(),
                                      phase='append' if i else 'empty', pool='orchard' if i else 'shared',
                                      position=14 if i else 0))
        self.replies = [[dict(request=q.copy(), result=row[-1]) for q, row in zip(self.requests, self.table)]
                        for _ in self.steps]

    def compare(self):
        put_rows(self.out/'sdk.output.jsonl', self.sdk)
        put_rows(self.out/'note-tree.jsonl', [
            dict(step=step, request=json.dumps(self.requests), reply=json.dumps(replies))
            for step, replies in zip(self.steps, self.replies, strict=True)])
        coverage = {}
        check_note_tree(self.out, self.inputs, {self.steps[1]}, coverage=coverage)
        return coverage

    def test_result_only_at_install_observer_and_restoration(self):
        self.assertEqual(self.compare(), dict(compared=6, observer=2, other=4, sdkKeys=2, totalizedNulls=0))
        for step, replies in zip(self.steps, self.replies, strict=True):
            for reply in replies:
                with self.subTest(step=step, phase=reply['request']['phase']):
                    original = reply['result']
                    reply['result'] = ZERO
                    with self.assertRaises(CompressionError) as caught:
                        self.compare()
                    self.assertEqual((caught.exception.stage, caught.exception.label), ('result', step))
                    reply['result'] = original

    def test_missing_and_conflicting_sdk_evidence(self):
        row = self.sdk[0]['table'].pop()
        with self.assertRaises(CompressionError) as caught:
            self.compare()
        self.assertEqual(caught.exception.stage, 'uncompared')
        self.sdk.append(dict(table=[row, [0, self.empty, self.empty, ZERO]]))
        put_rows(self.out/'steps.jsonl', [dict(actor='sdk', label=label) for label in ('first', 'second')])
        with self.assertRaises(CompressionError) as caught:
            self.compare()
        self.assertEqual(caught.exception.stage, 'conflict')

    def test_null_is_totalized_only_against_zero(self):
        self.replies[0][0]['result'] = None
        with self.assertRaises(CompressionError) as caught:
            self.compare()
        self.assertEqual(caught.exception.stage, 'result')
        # Model-only exceptional compression. A missing field is not null.
        self.sdk[0]['table'][0][-1] = ZERO
        for replies in self.replies[1:]:
            replies[0]['result'] = ZERO
        self.assertEqual(self.compare()['totalizedNulls'], 1)
        del self.replies[0][0]['result']
        with self.assertRaises(CompressionError) as caught:
            self.compare()
        self.assertEqual(caught.exception.stage, 'missing result')

    def test_echo_is_separate_from_result(self):
        self.replies[0][1]['request']['position'] += 1
        with self.assertRaises(QualificationError):
            self.compare()


if __name__ == '__main__':
    unittest.main()
