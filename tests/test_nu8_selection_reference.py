import json
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import nu8_selection_reference as ref
import nu8_selection_observations as observed
import nu8_selection_scenarios as cases


class AnchorTests(unittest.TestCase):
    def test_certified_prefix_and_competing_originals(self):
        # Reviewed H599 legacy root. The full campaign reconstructs every
        # prefix entry; here only the three distinguishing heights are used.
        reader = observed.Observation.__new__(observed.Observation)
        reader.h, reader.active = 599, 'root'
        prefix = [None] * 600
        for h, block in cases.LEGACY_ANCHORS.items():
            prefix[h] = [h, {'blockHash': block}]
        reader.base = {'maps': {'prefix': prefix}}
        fixture = cases.data(Path(__file__).resolve().parents[1] / 'fixtures/nu8-acceptance/suffix.json')
        reader.blocks = {r['id']: cases.block_frame(bytes.fromhex(r['rawHex'])) for r in fixture['cases']}
        reader.paths = {'root': [], cases.A: [cases.A], cases.B: [cases.A, cases.B], cases.ALT: [cases.ALT]}
        def check(h, block, expected):
            reader.limits = {'anchor': {'height': h, 'block': block}, 'maxUndo': None, 'retainedFrom': 0}
            for path in reader.paths:
                with self.subTest(height=h, block=block, path=path):
                    self.assertEqual(reader.permitted(path), 'checked' if path in expected else 'outsideAnchor')
        for h, block in cases.LEGACY_ANCHORS.items():
            check(h, block, reader.paths)
            check(h, '00' * 32, ())
        hashes = {r['id']: r['headerHash'] for r in fixture['cases']}
        check(600, hashes[cases.A], (cases.A, cases.B))
        check(600, hashes[cases.ALT], (cases.ALT,))
        check(601, hashes[cases.B], (cases.B,))
        check(601, hashes[cases.A], ())
        check(602, hashes[cases.B], ())
        check(-1, cases.LEGACY_ANCHORS[599], ())


class MonetaryReceiptTests(unittest.TestCase):
    def setUp(self):
        self.reader = observed.Observation.__new__(observed.Observation)
        self.reader.h = 599
        self.reader.profile = 'profile'
        self.reader.paths = {'child': ['child']}
        self.reader.tip = {'root': 'old', 'child': 'new'}.__getitem__
        self.reader.money_assets = {}
        self.source = {'height': 600, 'parent': 'old', 'block': 'new', 'fingerprint': 'original', 'receivedAt': 7}
        self.reader.sources = {'child': self.source}
        startup = {'batch': self.batch([]), 'assurance': []}
        self.journal = observed._ChargeJournal(startup, 15)
        self.journal.command(startup, 'boot')

    @staticmethod
    def batch(rows):
        return {'session': 15, 'cap': 3, 'width': 2, 'quota': 2, 'entropy': 'os-after-freeze',
                'mode': 'conditional', 'attempts': len(rows), 'pending': 0, 'rows': rows}

    @staticmethod
    def charge(sequence, generation):
        return {'sequence': sequence, 'generation': generation, 'mode': 'conditional',
                'aggregate': True, 'abort': None, 'loss': None}

    def attempt(self, rows, generation, success):
        trace = {'parent': 'old', 'generation': generation, 'batch': self.batch(rows)}
        return self.journal.attempt(trace, generation, 600, success, 'attempt')

    def report(self, generation, tickets):
        edge = dict(self.source, generation=generation, attemptTickets=tickets, skippedOutputValue=0,
                    scheduledIssuance=20, deferredDelta=3, fdldfDelta=2, reserveDelta=-1, publicLedgerDelta=20)
        return {'historicalRoot': 'old', 'historicalRootHeight': 599, 'historicalTip': 'old',
                'historicalHeight': 599, 'activationPredecessor': {}, 'selected': {'height': 600, 'tip': 'new',
                                                                                'profile': 'profile'},
                'historicalSkippedOutputValue': 0, 'modernSkippedOutputValue': 0, 'historicalClaimLoss': 0,
                'storedSeedCredit': 0, 'historicalSources': [], 'modernEdges': [edge]}

    def test_selected_receipts_come_from_replay_not_admission_or_failed_attempt(self):
        admitted = [self.charge(0, 599)]
        contender = self.attempt(admitted, 599, True)
        charged = [*admitted, self.charge(1, 601)]
        self.attempt(charged, 601, False)
        installed = [*charged, self.charge(2, 602)]
        receipt = self.attempt(installed, 602, True)
        self.journal.command({'batch': self.batch(installed)}, 'publish')
        checked = self.report(599, [0])
        published = self.report(602, [2])
        self.reader.monetary('child', checked, {'child': contender}, 'contender')
        self.reader.monetary('child', published, {'child': receipt}, 'installed')
        observed._monetary_agreement(published, checked, 'same settlement, fresh receipts')

        for generation, tickets, diagnostic in [(599, [2], 'edge generation'), (602, [1], 'edge tickets')]:
            with self.subTest(generation=generation, tickets=tickets), self.assertRaisesRegex(ValueError, diagnostic):
                self.reader.monetary('child', self.report(generation, tickets), {'child': receipt}, 'installed')
        with self.assertRaisesRegex(ValueError, 'attempt-to-command charge journal'):
            self.journal.command({'batch': self.batch([installed[0], installed[2]])}, 'publish')

    def test_attempt_cannot_adopt_another_generations_charge(self):
        with self.assertRaisesRegex(ValueError, 'fresh charge occurrence'):
            self.attempt([self.charge(0, 601)], 602, True)


class FiniteSelectionTests(unittest.TestCase):
    def setUp(self):
        self.light = 0x1d00ffff
        self.heavy = 0x01010000
        self.a = ref._edge("a", self.light, 101)
        self.b = ref._edge("b", self.light, 102)
        self.x = ref._edge("x", self.heavy, 102)
        self.active = [self.a, self.b]
        self.opts = dict(base_height=100, base_work=123, activation=102,
                         horizon=100, max_undo=2)

    def test_capacity_is_not_selection(self):
        self.assertEqual(ref.capacity_example(),
                         {'winner': 'leaf', 'ranking': ['leaf', 'prefix'], 'required': 1025,
                          'fitsLegacyLimit': False, 'fitsRaised': True})

    def test_exact_work_and_bounds(self):
        self.assertEqual(ref.compact_work(self.heavy), 1 << 255)
        self.assertEqual(ref.compact_work(self.light), (1 << 256) // ((0xffff << 208) + 1))
        self.assertEqual(ref.compact_work(0x220000ff), (1 << 256) // ((0xff << 248) + 1))
        for bits in (True, -1, 1 << 32, 0, 0x1d80ffff, 0x01000001, 0x22000100):
            with self.subTest(bits=bits), self.assertRaises(ValueError):
                ref.compact_work(bits)
        c = ref._candidate("c", 0, [self.a, self.x])
        result = ref.compare_ranking([c], self.active, **self.opts)
        self.assertEqual(int(result["work"]["c"]), 123 + ref.compact_work(self.light) + (1 << 255))
        self.assertEqual(result["common_height"]["c"], 101)

    def test_policy_horizon_and_all_contenders(self):
        candidates = [ref._candidate("active", 2, self.active),
                      ref._candidate("heavy", 1, [self.a, self.x]),
                      ref._candidate("pending", 0, [self.a, self.x], "pending")]
        result = ref.compare_ranking(candidates, self.active, **self.opts)
        self.assertEqual(result["ranking"], ["heavy", "active"])
        self.assertEqual(result["ineligible"], {"pending": "pending"})
        self.assertTrue(ref.compare_real_ranking(["heavy", "active"], candidates, self.active, **self.opts)["matches"])
        self.assertFalse(ref.compare_real_ranking(["active"], candidates, self.active, **self.opts)["matches"])
        with self.assertRaises(ValueError):
            ref.compare_real_ranking("heavy", candidates, self.active, **self.opts)
        self.assertEqual(ref.compare_ranking(candidates, self.active, **dict(self.opts, horizon=102))["ineligible"]["heavy"], "horizon")
        self.assertEqual(ref.compare_ranking(candidates, self.active, **dict(self.opts, max_undo=0))["ineligible"]["heavy"], "max_undo")
        self.assertEqual(ref.compare_ranking(candidates, self.active, **self.opts, anchor="missing")["ineligible"]["heavy"], "anchor")
        self.assertEqual(ref.compare_ranking(candidates, self.active, **self.opts, allowed={"heavy"})["ineligible"]["active"], "policy")
        self.assertEqual(ref.compare_ranking(candidates, self.active, **self.opts, anchor="a")["ranking"][0], "heavy")

    def test_ties_retry_and_phase(self):
        notices = {}
        self.assertEqual(ref.notice(notices, "one"), 0)
        self.assertEqual(ref.notice(notices, "two"), 1)
        self.assertEqual(ref.notice(notices, "one"), 0)
        one = ref._candidate("one", 0, [self.a, self.x], "future", completion=10)
        two = ref._candidate("two", 1, [self.a, dict(self.x, occurrence="y")], completion=1)
        self.assertEqual(ref.compare_ranking([one, two], self.active, **self.opts)["ranking"], ["two"])
        one["status"] = "checked"
        self.assertEqual(ref.compare_ranking([two, one], self.active, **self.opts)["ranking"], ["one", "two"])
        bad = ref._candidate("bad", 3, [dict(self.a, phase="modern")])
        with self.assertRaises(ValueError):
            ref.compare_ranking([bad], self.active, **self.opts)
        with self.assertRaises(ValueError):
            ref.compare_ranking([one, dict(two, rank=0)], self.active, **self.opts)

    def test_exhaustive_controls_and_cli(self):
        result = ref.run()
        self.assertEqual(result["exhaustive_cases"], 4 ** 3 * 6 * 6)
        self.assertTrue(all(x["distinguished"] for x in result["countermodels"].values()))
        self.assertEqual(result["notice"]["first"], result["notice"]["retry"])
        self.assertEqual(result["future"], {"before": [], "after": ["deferred"]})
        self.assertEqual(result["unknown_parent_after_resolution"], ["pending"])
        script = Path(ref.__file__)
        output = subprocess.check_output([sys.executable, str(script)], text=True)
        self.assertEqual(json.loads(output), result)


if __name__ == "__main__":
    unittest.main()
