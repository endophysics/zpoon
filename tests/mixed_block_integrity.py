#!/usr/bin/env python3
"""Controls for the bounded gate's whole-block evidence consumer."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from historical_mixed_block_commitments import compare_native, compare_result, mixed_result, reconcile, require_current_bindings
from mixed_block_cases import requests
from mixed_block_context import ContextInvocation, _assert_component_refusal
from observations import identity
from qualification import QualificationError


class MixedBlockIntegrity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        by_id = {row["id"]: row for row in requests()}
        cls.expected = [mixed_result(by_id[name]) for name in (
            "mixed-count-1-v1", "mixed-count-8-repeated-v5", "mixed-parent-context-old",
        )]

    def test_intact_observations_are_accepted(self):
        self.assertEqual(self.expected[2]["status"], "ok")
        self.assertEqual(self.expected[2]["trace"][-1]["requests"][0]["stage"], "blockCommitment")
        reconcile(self.expected, deepcopy(self.expected))

    def test_missing_and_count_preserving_duplicate_cases_are_rejected(self):
        for rows in (self.expected[:-1], [self.expected[0], self.expected[0], self.expected[2]]):
            with self.assertRaisesRegex(QualificationError, "case inventory"):
                reconcile(self.expected, rows)

    def test_missing_tree_and_combined_layers_are_rejected(self):
        for phase in ("blockAuthParent", "blockCommitment"):
            changed = deepcopy(self.expected[2])
            changed["trace"] = [batch for batch in changed["trace"] if batch["requests"][0]["stage"] != phase]
            with self.subTest(phase=phase), self.assertRaisesRegex(QualificationError, "trace: JSON array length"):
                compare_result(self.expected[2], changed)

    def test_coordinate_corrected_donor_is_rejected(self):
        changed = deepcopy(self.expected[1])
        donor, target = changed["occurrences"][7], changed["occurrences"][5]
        changed["occurrences"][5] = {**donor, "ordinal": target["ordinal"], "span": target["span"]}
        with self.assertRaisesRegex(QualificationError, r"occurrences\[5\].txid"):
            compare_result(self.expected[1], changed)

    def test_foreign_header_and_suffix_are_rejected(self):
        for field in ("commitment", "transactions"):
            changed = deepcopy(self.expected[1])
            if field == "commitment":
                changed["block"][field] = "00" * 32
            else:
                changed["block"][field][-1] = changed["block"][field][-2]
            with self.subTest(field=field), self.assertRaisesRegex(QualificationError, f"block.{field}"):
                compare_result(self.expected[1], changed)

    def test_header_negatives_cannot_be_credited_before_combination(self):
        body = self.expected[2]
        for label in ("wrong-parent", "nonzero-terminator"):
            restored = {"height": 33, "historyRoot": "01" * 32}
            effective = {**restored, "historyRoot": body["request"]["parentHistoryRoot"]}
            invocation = ContextInvocation(identifier=label, lane="component", height=34, request=body["request"],
                reference_request=body["request"], prefix=Path("unused-prefix"), received_at=0, finalize=None,
                before=restored, effective=effective, after=None, header_rule="history-and-authorization",
                branch=0xC2D6D0B4, history_reset=False, original={}, receipts=(), stage=None)
            observed = {"request": invocation.request, "provider": "lean-staged", "status": "refused",
                        "kind": "header", "code": "combined-commitment", "scope": "header-component",
                        "restored": restored, "effective": effective, "before": effective,
                        "headerRule": invocation.header_rule, "branch": invocation.branch,
                        "historyReset": invocation.history_reset, "trace": body["trace"]}
            def compare(value):
                _assert_component_refusal(value, invocation, kind="header", code="combined-commitment",
                                          label=label, require_header=True)
            compare(observed)
            with self.subTest(case=label, poison="early-prepare"), self.assertRaisesRegex(QualificationError, "wrong refusal"):
                compare({**observed, "kind": "prepare", "code": "transaction-root"})
            with self.subTest(case=label, poison="mislabelled-early-trace"), self.assertRaisesRegex(QualificationError, "reached-exact-phase"):
                compare({**observed, "trace": observed["trace"][:-1]})
            with self.subTest(case=label, poison="restored-as-effective"), self.assertRaisesRegex(QualificationError, "effective"):
                compare({**observed, "before": restored, "effective": restored})

    def test_native_record_comparison_is_complete(self):
        expected = self.expected[2]
        native = {key: deepcopy(expected[key]) for key in (
            "request", "status", "block", "transactionRoot", "authorizationRoot", "combined",
        )}
        native["provider"] = "zebra-production"
        for transaction in native["block"]["transactions"]:
            for field in ("consensusBranchId", "authDigest", "orchard", "ironwood"):
                transaction.setdefault(field, None)
        compare_native(expected, native)
        for field in ("authDigest", "ironwood"):
            changed = deepcopy(native)
            changed["block"]["transactions"][-1].pop(field)
            with self.subTest(field=field), self.assertRaisesRegex(QualificationError, field):
                compare_native(expected, changed)

    def test_stale_source_profile_contract_or_provider_is_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            profile, provider = (Path(work) / name for name in ("profile.json", "provider"))
            profile.write_text('{"profileId":"configured"}\n')
            provider.write_text('#!/bin/sh\nexit 0\n')
            provider.chmod(0o700)
            binding = {"source": "current-source", "contract": "selected-contract", "inputs": [identity(profile)],
                       "executables": [identity(provider, executable=True)]}
            context = {"source": "current-source", "contract": "selected-contract"}
            require_current_bindings(binding, **context)
            for field in ("source", "contract"):
                with self.subTest(field=field), self.assertRaisesRegex(QualificationError, "contract or source"):
                    require_current_bindings(binding, **{**context, field: "stale"})
            for path, group in ((profile, "inputs"), (provider, "executables")):
                original = path.read_bytes()
                path.write_bytes(original + b"\n")
                with self.subTest(group=group), self.assertRaisesRegex(QualificationError, f"bound {group} identity changed"):
                    require_current_bindings(binding, **context)
                path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
