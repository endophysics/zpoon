"""Finite supplied-state controls; these do not constitute native branch replay."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import branch_reference as r
import branch_reference_cases as cases


class BranchReferenceTests(unittest.TestCase):
    def test_seeded_supplied_controls(self):
        result = r.check()
        self.assertEqual(result["scope"], "supplied-state-only")
        self.assertEqual(result["seeds"], [7, 719, 20261218])

    def test_extensional_maps_and_duplicate_keys(self):
        cuts, _ = cases.supplied()
        a = deepcopy(cuts[2])
        b = deepcopy(a)
        for name in r.MAPS:
            b["maps"][name].reverse()
        self.assertEqual(r.normalized(a), r.normalized(b))
        b["maps"]["utxos"].append(deepcopy(b["maps"]["utxos"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            r.normalized(b)
        del b["maps"]["ironwoodNullifiers"]
        with self.assertRaisesRegex(ValueError, "every map"):
            r.normalized(b)

    def test_inverse_before_images_and_absent_vs_null(self):
        cuts, _ = cases.supplied()
        before, after = deepcopy(cuts[0]), deepcopy(cuts[1])
        before["snapshot"][0]["state"]["nullable"] = None
        after["snapshot"][0]["state"]["newField"] = None
        model = r.Reference(before)
        issued = model.advance(after)
        # Same root, different frontier and a replaced Sprout anchor value.
        self.assertEqual(before["snapshot"][0]["state"]["sproutRoot"],
                         after["snapshot"][0]["state"]["sproutRoot"])
        self.assertNotEqual(before["maps"]["sproutAnchors"], after["maps"]["sproutAnchors"])
        model.detach([issued])
        model.compare(before)

    def test_association_and_malformed_edits_refuse_without_publication(self):
        cuts, _ = cases.supplied()
        model = r.Reference(cuts[0])
        issued = model.advance(cuts[1])
        record = model._records[-1]
        wrong_child = model.state
        wrong_child["nsmRaw"] += 1
        with self.assertRaisesRegex(r.Refusal, "wrong child"):
            r._inverse(wrong_child, record)
        altered = replace(record, parent_digest="0" * 64)
        model._records[-1] = altered
        with self.assertRaisesRegex(r.Refusal, "parent mismatch"):
            model.detach([issued])
        model.compare(cuts[1])
        self.assertEqual(model.generation, 2)

    def test_failed_switch_progress_never_publishes_and_recovers(self):
        cuts, replacement = cases.supplied()
        model = r.Reference(cuts[0])
        first = model.advance(cuts[1])
        second = model.advance(cuts[2])
        invalid = deepcopy(replacement)
        invalid["profile"]["profileId"] = "foreign"
        with self.assertRaises(r.Refusal):
            model.switch([second], [replacement, invalid])
        model.compare(cuts[2])
        self.assertEqual(model.head, second)
        self.assertGreater(model.generation, second + 1)
        new = model.switch([second], [replacement])
        self.assertGreater(new[0], second + 1)
        model.compare(replacement)
        model.detach(new)
        model.compare(cuts[1])
        self.assertEqual(model.head, first)

    def test_aba_and_records_from_same_height_other_fork(self):
        cuts, replacement = cases.supplied()
        model = r.Reference(cuts[0])
        model.advance(cuts[1])
        original = model.advance(cuts[2])
        token = model.prepare()
        model.detach([original])
        other = model.advance(replacement)
        with self.assertRaises(r.Refusal):
            model.detach([original])
        model.detach([other])
        model.advance(cuts[2])
        model.compare(cuts[2])
        with self.assertRaises(r.Stale):
            model.resume(token, cuts[3])
        model.compare(cuts[2])

    def test_non_mutating_forward_and_comparison(self):
        cuts, _ = cases.supplied()
        model = r.Reference(cuts[0])
        supplied = deepcopy(cuts[1])
        model.advance(supplied)
        supplied["maps"]["utxos"][0][1]["value"] = -1
        model.compare(cuts[1])
        observation = model.state
        observation["maps"]["prefix"].clear()
        model.compare(cuts[1])
        wrong = deepcopy(cuts[1])
        wrong["snapshot"][0]["state"]["height"] = True
        with self.assertRaises(AssertionError):
            model.compare(wrong)


if __name__ == "__main__":
    unittest.main()
