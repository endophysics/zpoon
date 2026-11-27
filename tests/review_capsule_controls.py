#!/usr/bin/env python3
"""Exercise portable-capsule snapshot consistency without retained artifacts."""
from __future__ import annotations

import copy
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_review_capsule as capsule


class ReviewCapsuleControls(unittest.TestCase):
    height = 424
    tip = "ab" * 32

    @classmethod
    def consistent_snapshot(cls) -> dict:
        state = {
            "era": "nu6_3",
            "height": cls.height,
            "tip": cls.tip,
            "chainWork": "50959",
            "deferredValueBalance": 4_350_000_000,
            "ironwoodRoot": "cd" * 32,
            "ironwoodLeafCount": 3,
            "ironwoodValueBalance": 95_476_111,
        }
        components = [
            {"component": name, "sha256": f"{index + 1:064x}"}
            for index, name in enumerate(capsule.NU63_SNAPSHOT_COMPONENTS)
        ]
        counts = [28, 1_100, 5, 8, 110, 2, 2, cls.height + 1, 13, 16, 4, 3]
        identity = {field: state[field] for field in capsule.NU63_IDENTITY_FIELDS}
        receipt = {
            "identity": identity,
            "stateSha256": "11" * 32,
            "completionSha256": "22" * 32,
            "componentSha256": components,
            "counts": counts,
            "bytes": 334_565,
        }
        return {
            "eventOrder": 852,
            "state": state,
            "snapshots": [
                {"source": "candidate", "snapshot": copy.deepcopy(receipt)},
                {"source": "canopy-reference", "snapshot": copy.deepcopy(receipt)},
            ],
        }

    def assert_snapshot_inconsistent(self, snapshot: dict, diagnostic: str) -> None:
        with self.assertRaisesRegex(ValueError, f"snapshot consistency: {diagnostic}"):
            capsule._verify_snapshot(snapshot, self.height, self.tip)

    def test_known_consistent_nu63_snapshot_passes(self):
        capsule._verify_snapshot(self.consistent_snapshot(), self.height, self.tip)

    def test_reference_ironwood_nullifier_digest_disagreement_fails(self):
        snapshot = self.consistent_snapshot()
        reference = snapshot["snapshots"][1]["snapshot"]
        reference["componentSha256"][-1]["sha256"] = "0" * 64
        self.assert_snapshot_inconsistent(snapshot, "ironwoodNullifiers digest differs")

    def test_duplicate_component_cannot_hide_missing_ironwood_nullifiers(self):
        snapshot = self.consistent_snapshot()
        for source in snapshot["snapshots"]:
            components = source["snapshot"]["componentSha256"]
            components[-1] = copy.deepcopy(components[0])
        self.assert_snapshot_inconsistent(snapshot, "candidate components are not the canonical NU6.3 inventory and order")

    def test_scalar_ironwood_balance_must_match_both_identities(self):
        snapshot = self.consistent_snapshot()
        snapshot["state"]["ironwoodValueBalance"] += 1
        self.assert_snapshot_inconsistent(snapshot, "candidate identity disagrees with the scalar state")

    def test_multiplicity_count_and_whole_digest_controls_fail(self):
        trials = []
        duplicate_source = self.consistent_snapshot()
        duplicate_source["snapshots"].append(copy.deepcopy(duplicate_source["snapshots"][0]))
        trials.append((duplicate_source, "expected one ordered candidate and canopy reference"))
        mismatched_count = self.consistent_snapshot()
        mismatched_count["snapshots"][1]["snapshot"]["counts"][-1] += 1
        trials.append((mismatched_count, "ironwoodNullifiers count differs"))
        mismatched_state_digest = self.consistent_snapshot()
        mismatched_state_digest["snapshots"][1]["snapshot"]["stateSha256"] = "ff" * 32
        trials.append((mismatched_state_digest, "stateSha256 differs"))
        for snapshot, diagnostic in trials:
            with self.subTest(diagnostic=diagnostic):
                self.assert_snapshot_inconsistent(snapshot, diagnostic)

    def test_original_selected_manifest_digest_rejects_byte_tampering(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-capsule-controls-") as directory:
            root = Path(directory)
            for name in capsule.FILES:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"")
            manifest = root / "manifest.json"
            selected = b'{"selected":true}\n'
            manifest.write_bytes(selected)
            selected_digest = capsule.sha256(manifest)
            manifest.write_bytes(selected.replace(b"true", b"frue"))
            with self.assertRaisesRegex(ValueError, "capsule manifest SHA-256 differs from the selected digest"):
                capsule.verify(root, selected_digest)


if __name__ == "__main__":
    unittest.main()
