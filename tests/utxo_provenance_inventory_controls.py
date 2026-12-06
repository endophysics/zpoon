"""Required provenance identities must survive generator and observation omissions."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import utxo_provenance_execution as execution
from utxo_provenance_requirements import inventory, signing_selector

SCENARIO = "scenario:history-utxo-provenance-execution"


def obligation():
    model = json.loads((ROOT / "requirements/model.json").read_bytes())
    row, = [row for row in model["scenarios"] if row["id"] == SCENARIO]
    return inventory(row)


class ConsumerInventoryControls(unittest.TestCase):
    def setUp(self):
        self.required = obligation()
        self.history = self.required["histories"]["v6-history-consumer"]
        self.raw = {height: f"fixed original occurrence H{height}".encode() for height in (425, 426)}
        self.uses = [row | {"rawSha256": sha256(self.raw[row["height"]]).hexdigest()}
                     for row in self.required["consumers"]["v6-history-consumer"]]
        self.rows = {height: [signing_selector(use) for use in self.uses if use["height"] == height]
                     for height in (425, 426)}

    def plan(self, calls):
        return [SimpleNamespace(label=f"H{height}", height=height, rejection=None,
                request={"kind": "block" if height else "genesis", "snapshot": height in self.history["snapshots"],
                         "raw": self.raw.get(height, b"").hex(), "signing": calls.get(height, [])})
                for height in range(self.history["through"] + 1)]

    def test_exact_reviewed_consumer_ids_and_coordinates(self):
        uses = [
            (name, self.required["histories"][name]["profile"], row["id"], row["height"], row["ordinal"],
             row["format"], row["target"], row["inputIndex"], row["hashType"], row["origins"], row["authorizationSpan"])
            for name in ("v5-history-consumer", "v6-history-consumer") for row in self.required["consumers"][name]
        ]
        self.assertEqual(uses, [
            ("v5-history-consumer", "configured-regtest-nu62", "v5-transparent-from-v5", 414, 2,
             "v5", "transparent", 0, 1, [[413, 2, 0, 5]], None),
            ("v6-history-consumer", "configured-regtest-nu63", "v6-transparent-from-v5", 425, 1,
             "v6", "transparent", 0, 1, [[422, 1, 0, 5]], None),
            ("v6-history-consumer", "configured-regtest-nu63", "v6-sapling-binding-with-transparent", 425, 1,
             "v6", "saplingBinding", None, None, [[422, 1, 0, 5]], [3701, 3765]),
            ("v6-history-consumer", "configured-regtest-nu63", "v6-transparent-from-v6", 426, 2,
             "v6", "transparent", 0, 1, [[425, 1, 0, 6]], None),
        ])
        self.assertEqual(execution._validate_plan(self.history, self.plan(self.rows), self.uses),
                         [row["id"] for row in self.uses])

    def test_plan_rejects_all_v6_consumers_omitted(self):
        with self.assertRaisesRegex(ValueError, "required consumer identities"):
            execution._validate_plan(self.history, self.plan({}), self.uses)

    def test_plan_rejects_only_shielded_consumer_omitted(self):
        calls = deepcopy(self.rows)
        calls[425].pop()
        with self.assertRaisesRegex(ValueError, "required consumer identities"):
            execution._validate_plan(self.history, self.plan(calls), self.uses)

    def test_plan_rejects_same_count_duplicate_transparent(self):
        calls = deepcopy(self.rows)
        calls[425][1] = calls[425][0].copy()
        with self.assertRaisesRegex(ValueError, "required consumer identities"):
            execution._validate_plan(self.history, self.plan(calls), self.uses)

    def test_plan_rejects_wrong_original_occurrence(self):
        calls = deepcopy(self.rows)
        calls[424] = [calls[425].pop()]
        with self.assertRaisesRegex(ValueError, "H424/required consumer identities"):
            execution._validate_plan(self.history, self.plan(calls), self.uses)
        calls = deepcopy(self.rows)
        calls[425][1]["ordinal"] = 2
        with self.assertRaisesRegex(ValueError, "H425/required consumer identities"):
            execution._validate_plan(self.history, self.plan(calls), self.uses)
        plan = self.plan(self.rows)
        plan[425].request["raw"] = plan[426].request["raw"]
        with self.assertRaisesRegex(ValueError, "H425/planned original occurrence"):
            execution._validate_plan(self.history, plan, self.uses)

    def test_collection_rejects_missing_actual_observation(self):
        calls = self.rows[425]
        expected = [row | {"digest": str(index) * 64, "previousOutputs": [{"value": 4, "scriptPubKey": "51"}],
                           "authorizationSpan": None if index == 0 else [3701, 3765]}
                    for index, row in enumerate(calls)]
        uses = [row for row in self.uses if row["height"] == 425]
        self.assertEqual(execution._observe_consumers(expected, uses, expected, "H425"), [row["id"] for row in uses])
        with self.assertRaisesRegex(ValueError, "required consumer identities"):
            execution._observe_consumers(expected[:1], uses, expected, "H425")
        with self.assertRaisesRegex(ValueError, "required consumer identities"):
            execution._observe_consumers([expected[0], expected[0]], uses, expected, "H425")

    def test_plan_rejects_missing_snapshot_or_competing_candidate(self):
        plan = self.plan(self.rows)
        plan[425].request["snapshot"] = False
        with self.assertRaisesRegex(ValueError, "required history steps"):
            execution._validate_plan(self.history, plan, self.uses)
        spec = self.required["histories"]["same-block-and-repair"]
        plan = [SimpleNamespace(label=f"H{h}", height=h, rejection=None,
                request={"kind": "block" if h else "genesis", "snapshot": h in spec["snapshots"], "signing": []})
                for h in range(spec["through"] + 1)]
        with self.assertRaisesRegex(ValueError, "required history steps"):
            execution._validate_plan(spec, plan, [])

    def test_representation_domains_reject_omission_and_substitution(self):
        cases = execution._representation_cases(ROOT)
        required = self.required["representations"]
        execution._validate_representations(cases, required)
        with self.assertRaisesRegex(ValueError, "required representation identities"):
            execution._validate_representations(cases[:-1], required)
        with self.assertRaisesRegex(ValueError, "required representation identities"):
            execution._validate_representations([*cases[:-1], (cases[-1][0], cases[0][1])], required)


if __name__ == "__main__":
    unittest.main()
