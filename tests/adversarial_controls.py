"""Selected work and decoded component transport are semantic evidence, not labels."""
from __future__ import annotations

import copy
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import catalog
from historical_adversarial import command, settings
from historical_cases import campaign_requirements, planned_inventory, received, require_inventory, select_cases
from integrity import read_contract
import transition_cases
from qualification import QualificationError


class AdversarialControls(unittest.TestCase):
    def test_same_verdict_does_not_hide_changed_decoded_input(self):
        name = "transparent-output-index-over-unspendable"
        cases = select_cases(seed=17717, generated=0, case_id=name)
        original = {"id": name, "decoded": cases[name]["decodedInput"], "observed": cases[name]["expected"]}
        profile = {"sha256": "selected-profile"}
        report = {"schemaVersion": 1, "profileSha256": profile["sha256"], "observations": [original]}
        received(report, cases, profile)
        trial = copy.deepcopy(report)
        trial["observations"][0]["decoded"]["transaction"]["outputs"][1]["script"] = [0x51]
        with self.assertRaisesRegex(QualificationError, "changed decoded input"):
            received(trial, cases, profile)

    def test_changed_operator_commitment_refuses_to_run(self):
        selected = json.loads((ROOT / "profiles/execution.json").read_text())
        with tempfile.TemporaryDirectory(prefix="zpoon-adversarial-test-") as work:
            root = Path(work)
            path = root / "profiles" / "execution.json"
            path.parent.mkdir()
            path.write_text(json.dumps(selected))
            settings(root, "mandatory")
            selected["adversarial"]["operatorSetSha256"] = "0" * 64
            path.write_text(json.dumps(selected))
            with self.assertRaisesRegex(QualificationError, "operator inventory changed"):
                settings(root, "mandatory")

    def test_omitted_required_positive_blocks_fast_command_before_build(self):
        name = "upgrade-context-before-nu6"
        original = transition_cases.iter_cases

        def omitted(**options):
            return (case for case in original(**options) if case["id"] != name)

        digest = read_contract(ROOT / "requirements/current-contract.json")["digest"]
        with tempfile.TemporaryDirectory(prefix="zpoon-adversarial-test-") as work:
            target = Path(work) / "missing"
            with patch.object(transition_cases, "iter_cases", omitted), \
                    redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                result = command(ROOT, target, digest=digest, tier="fast")
            self.assertEqual(result["status"], "failed")
            self.assertIn(f"missing=['{name}']", result["failure"]["diagnostic"])
            self.assertFalse((target / "experiments").exists())
            self.assertTrue((target / "adversarial.json").is_file())

    def test_unreviewed_fast_operator_removal_cannot_redefine_the_gate(self):
        digest = read_contract(ROOT / "requirements/current-contract.json")["digest"]
        changed = catalog.load(ROOT)
        campaign, = [row["neutral_campaign"] for row in changed["scenarios"] if row["id"] == catalog.ADVERSARIAL_SCENARIO]
        campaign["fast_operators"].remove("receipt-ignore-rawsha256")
        with tempfile.TemporaryDirectory(prefix="zpoon-adversarial-test-") as work:
            target = Path(work) / "unreviewed"
            with patch.object(catalog, "load", return_value=changed), \
                    redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                result = command(ROOT, target, digest=digest, tier="fast")
            self.assertEqual(result["status"], "failed")
            self.assertIn("neutral campaign inventory differs from the selected contract", result["failure"]["diagnostic"])
            self.assertFalse((target / "experiments").exists())

    def test_same_count_substitution_and_generated_shortfall_fail(self):
        seed, generated = 17717, 2
        requirements = campaign_requirements(ROOT)
        planned = planned_inventory(select_cases(seed=seed, generated=generated))
        require_inventory(requirements, planned, seed=seed, generated=generated)
        altered = [
            {**row, "id": "unrelated-preserves-aggregate-count"} if row["id"] == "upgrade-context-before-nu6" else row
            for row in planned
        ]
        with self.assertRaisesRegex(QualificationError, "missing=.*upgrade-context-before-nu6.*unexpected=.*unrelated"):
            require_inventory(requirements, altered, seed=seed, generated=generated)
        index = next(index for index, row in enumerate(planned) if row["domain"] == "funding" and row["generator"])
        with self.assertRaisesRegex(QualificationError, "funding/funding-multiset-v1"):
            require_inventory(requirements, planned[:index] + planned[index + 1:], seed=seed, generated=generated)
        families = [row for row in planned if row["domain"] == "transition" and row["generator"]]
        missing = next(row for row in families if row["generator"]["name"] == "nullifier-ironwood-lcg-v1")
        substitute = next(row for row in families if row["generator"]["name"] == "transition-cases-lcg-v1")
        replacement = {**substitute, "id": "unrelated-generated-case",
                       "generator": {**substitute["generator"], "ordinal": 99}}
        # A second family in the same domain cannot make up this first family's missing work.
        with self.assertRaisesRegex(QualificationError, "transition/nullifier-ironwood-lcg-v1"):
            require_inventory(requirements, [replacement if row is missing else row for row in planned],
                              seed=seed, generated=generated)


if __name__ == "__main__":
    unittest.main()
