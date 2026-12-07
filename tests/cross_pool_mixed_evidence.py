#!/usr/bin/env python3
"""Focused controls for the mixed-pool evidence consumer."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from cross_pool_mixed_evidence import (  # noqa: E402
    IDS,
    _REQUIRED_SOURCE,
    _assert_case_inventory,
    _assert_late_session,
    _assert_receipts,
    _assert_selection_witnesses,
    _assert_sprout_mapping,
    _assert_sprout_trace,
    _assert_synthetic_namespace_component,
    _control_snapshot,
    _flow,
    _snapshot,
    _pool_state,
    _issued_coordinate,
    _sprout_anchor_map,
    _sprout_trace_controls,
)
from qualification import QualificationError  # noqa: E402


class CrossPoolMixedEvidenceControls(unittest.TestCase):
    @staticmethod
    def _flow(format_, commitments=None, delta=None, previous=None, origins=None, disabled=None, ordinal=1):
        return {"ordinal": ordinal, "format": format_, "previousOutputs": previous or [], "previousOrigins": origins or [],
                "nullifiers": {"sprout": [], "sapling": [], "orchard": [], "ironwood": []},
                "disabledNullifiers": disabled or {"orchard": [], "ironwood": []},
                "commitments": commitments or {"sprout": 0, "sapling": 0, "orchard": 0, "ironwood": 0},
                "delta": delta or {"transparent": 0, "sprout": 0, "sapling": 0, "orchard": 0, "ironwood": 0}}

    def _source_rows(self):
        flows = {
            IDS["nu5_h34"]: [self._flow("v5"), self._flow(
                "v4", previous=[{"value": 1, "scriptPubKey": "51"}],
                origins=[{"originHeight": 34, "originTransactionOrdinal": 1, "originVersion": 5}], ordinal=2)],
            IDS["nu63_h420"]: [self._flow("v6", disabled={"orchard": [], "ironwood": ["aa" * 32]})],
            IDS["nu63_h422"]: [self._flow("v5", {"sprout": 0, "sapling": 0, "orchard": 1, "ironwood": 0}),
                                 self._flow("v6")],
            IDS["nu63_h424"]: [self._flow("v6", {"sprout": 0, "sapling": 0, "orchard": 2, "ironwood": 1},
                                             {"transparent": 0, "sprout": 0, "sapling": 0,
                                              "orchard": -7, "ironwood": 6})],
            IDS["nu7_h480"]: [self._flow("v6")],
            IDS["nu7_h481"]: [self._flow("v5", {"sprout": 0, "sapling": 0, "orchard": 2, "ironwood": 0}),
                                self._flow("v6")],
        }
        return [{"id": identifier, "lane": lane, "height": height, "receiptLevel": level, "flows": flows[identifier],
                 "feeTotal": {IDS["nu63_h424"]: 10_000, IDS["nu7_h481"]: 1}.get(identifier, 0),
                 "sproutTrace": _assert_sprout_trace(
                     {"block": {"transactions": [{"joinSplits": []}]}}, [], (), identifier),
                 "sharedAccounting": {
                     "authority": "profile-consensus-and-original-byte-flow",
                     "deferred": {"contribution": 0, "disbursement": 0},
                     "issued": {"reserveExcluded": True},
                 },
                 "lifecycle": {
                     "beforeInactiveComponents": ["ironwood"] if identifier == IDS["nu63_h420"] else [],
                     "afterInactiveComponents": [],
                     "beforeHistory": {"branchId": 0, "leafCount": 7},
                     "afterHistory": {"branchId": 1 if identifier == IDS["nu7_h480"] else 0,
                                      "leafCount": 1 if identifier == IDS["nu7_h480"] else 8},
                 }}
                for identifier, (lane, _, _, height, level) in _REQUIRED_SOURCE.items()]

    @staticmethod
    def _snapshot(values):
        return [{"schemaVersion": 2, "outcome": "snapshot_begin", "state": values, "storedNsmValueBalance": 0},
                {"schemaVersion": 2, "outcome": "snapshot_end", "counts": {}}]

    def test_ordered_flow_keeps_gross_pool_contributions_and_fee(self):
        nullifier = "ab" * 32
        transaction = {
            "inputs": [], "outputs": [], "joinSplits": [], "saplingBalance": 0,
            "saplingSpends": [], "saplingCommitments": [],
            "orchard": {"valueBalance": 7, "anchor": "01" * 32,
                        "actions": [{"nullifier": nullifier}]},
            "ironwood": {"valueBalance": -6, "anchor": "02" * 32,
                         "actions": [{"nullifier": nullifier}]},
        }
        flow = _flow(transaction, [], 100, ordinal=1, format_="v6")
        self.assertEqual(flow["released"]["orchard"], 7)
        self.assertEqual(flow["deposited"]["ironwood"], 6)
        self.assertEqual(flow["delta"]["orchard"], -7)
        self.assertEqual(flow["delta"]["ironwood"], 6)
        self.assertEqual(sum(flow["delta"].values()), -1)
        disabled = deepcopy(transaction)
        disabled["orchard"]["enableSpends"] = False
        disabled["ironwood"]["enableSpends"] = False
        disabled_flow = _flow(disabled, [], 100, ordinal=1, format_="v6")
        self.assertEqual(disabled_flow["nullifiers"]["orchard"], [nullifier])
        self.assertEqual(disabled_flow["nullifiers"]["ironwood"], [nullifier])
        self.assertEqual(disabled_flow["disabledNullifiers"]["orchard"], [nullifier])
        self.assertEqual(disabled_flow["disabledNullifiers"]["ironwood"], [nullifier])

    def test_inventory_and_same_count_occurrence_substitution_are_rejected(self):
        rows = self._source_rows()
        _assert_case_inventory(rows)
        _assert_selection_witnesses(rows)
        with self.assertRaises(QualificationError):
            _assert_case_inventory(rows[1:])
        substituted = deepcopy(rows)
        substituted[-1]["id"] = IDS["nu7_h480"]
        with self.assertRaises(QualificationError):
            _assert_case_inventory(substituted)
        associated = deepcopy(rows)
        associated[3]["flows"][0]["commitments"]["orchard"] = 1
        associated[3]["flows"][0]["commitments"]["ironwood"] = 2
        with self.assertRaises(QualificationError):
            _assert_selection_witnesses(associated)
        inconsistent_trace = deepcopy(rows)
        inconsistent_trace[0]["sproutTrace"]["steps"].append({"txIndex": 0})
        with self.assertRaisesRegex(QualificationError, r"sprout-trace-domain\.steps"):
            _assert_selection_witnesses(inconsistent_trace)

    def test_synthetic_equal_bytes_keep_disabled_zero_balance_namespaces_separate(self):
        same = "aa" * 32
        witness = {
            "provenance": "synthetic-source-component",
            "orchard": {"balance": 0, "anchor": "bb" * 32, "parentAnchors": ["bb" * 32],
                        "nullifiers": [same], "enabled": False},
            "ironwood": {"balance": 0, "anchor": "cc" * 32, "parentAnchors": ["cc" * 32],
                         "nullifiers": [same], "enabled": False},
        }
        _assert_synthetic_namespace_component(witness)
        for mutate in (
            lambda value: value["orchard"].update(nullifiers=[same, same]),
            lambda value: value["ironwood"].update(parentAnchors=[]),
            lambda value: value["orchard"].update(enabled=True),
            lambda value: value.pop("ironwood"),
        ):
            altered = deepcopy(witness)
            mutate(altered)
            with self.assertRaises(QualificationError):
                _assert_synthetic_namespace_component(altered)

    def test_exact_sprout_mapping_rejects_same_key_payload_and_silent_extra(self):
        a, b, c = ("11" * 32, "22" * 32, "33" * 32)
        parent = _sprout_anchor_map([{"root": a, "frontier": "aa", "leafCount": 4}], "parent")
        installed = _sprout_anchor_map([
            {"root": a, "frontier": "aa", "leafCount": 4},
            {"root": b, "frontier": "bb", "leafCount": 6},
        ], "installed")
        current = {"root": b, "frontier": "bb", "leaves": 6}
        _assert_sprout_mapping(parent, installed, current, "positive")
        same_key = deepcopy(installed)
        same_key[a]["frontier"] = "cc"
        with self.assertRaisesRegex(QualificationError, "exact TreeState mapping"):
            _assert_sprout_mapping(parent, same_key, current, "same-key")
        silent_extra = deepcopy(installed)
        silent_extra[c] = {"root": c, "frontier": "cc", "leaves": 8}
        with self.assertRaisesRegex(QualificationError, "exact TreeState mapping"):
            _assert_sprout_mapping(parent, silent_extra, current, "extra")

    def test_snapshot_schema_and_trace_reference_refuse_malformed_state(self):
        accepted, entries = _snapshot(_control_snapshot(), "dormant", pool_effects=True)
        self.assertEqual(accepted["inactiveComponents"], ["orchard", "ironwood"])
        self.assertNotIn("orchardAnchors", entries)
        with self.assertRaisesRegex(QualificationError, "serialized state is not omitted"):
            _pool_state({"inactiveComponents": ["orchard", "ironwood"], "orchardRoot": "00" * 32},
                        "orchard", "dormant-corruption")
        profile = {"consensus": {"activations": {}}}
        dormant_state = {"height": 34, "inactiveComponents": ["ironwood"]}
        self.assertEqual(_issued_coordinate(dormant_state, "ironwoodValueBalance", profile, "accounting",
                                            dormant_transport_checked=True), (0, True))
        with self.assertRaisesRegex(QualificationError, "issued projection"):
            _issued_coordinate(dormant_state, "ironwoodValueBalance", profile, "accounting",
                               dormant_transport_checked=False)
        with self.assertRaisesRegex(QualificationError, "issued projection"):
            _issued_coordinate(dormant_state | {"ironwoodRoot": "00" * 32},
                               "ironwoodValueBalance", profile, "accounting", dormant_transport_checked=True)
        missing = _control_snapshot()
        missing[-1]["counts"]["sproutAnchors"] = 1
        with self.assertRaisesRegex(QualificationError, "sproutAnchors snapshot count"):
            _snapshot(missing, "missing", pool_effects=True)
        duplicate = [{"root": "44" * 32, "frontier": "aa", "leafCount": 4}] * 2
        with self.assertRaisesRegex(QualificationError, "duplicate Sprout anchor key"):
            _sprout_anchor_map(duplicate, "duplicate")
        with self.assertRaisesRegex(QualificationError, "TreeState payload"):
            _sprout_anchor_map([{"root": "44" * 32, "frontier": "aa", "leafCount": True}], "ill-typed")
        trace = _sprout_trace_controls()
        self.assertEqual([row["outcome"] for row in trace], ["accepted", "accepted", "refused", "refused", "refused", "refused"])

    def test_sprout_append_requires_associated_parent_and_installed_tree(self):
        reference = {"block": {"transactions": [{"joinSplits": [{"anchor": "11" * 32}]}],
                               "hash": "22" * 32, "rawSha256": "33" * 32}}
        before = {"tip": "44" * 32, "sproutFrontier": "aa"}
        after = {"height": 2, "sproutRoot": "55" * 32, "sproutFrontier": "bb"}
        block = {"height": 2, "parentHash": before["tip"], "blockHash": reference["block"]["hash"],
                 "rawSha256": reference["block"]["rawSha256"]}
        script = {"ok": True, "code": "ok", "job": {**block, "kind": 1, "txIndex": 0, "previousOutputs": []}}
        append = {"ok": True, "code": "ok", "job": {**block, "kind": 4, "sproutFrontier": "aa"},
                  "sproutRoot": "55" * 32, "sproutFrontier": "bb"}
        flows = [{"ordinal": 0, "previousOutputs": []}]
        _assert_receipts((script, append), reference, flows, before, after, "original")
        for wrong in (append | {"sproutFrontier": "cc"},
                      append | {"job": append["job"] | {"sproutFrontier": "cc"}}):
            with self.assertRaisesRegex(QualificationError, "Sprout append receipt"):
                _assert_receipts((script, wrong), reference, flows, before, after, "mismatched")

    def test_supplied_total_witness_requires_late_amount_branch_and_healthy_retry(self):
        maximum = 100
        fields = ("transparentValueBalance", "sproutValueBalance", "saplingValueBalance", "orchardValueBalance",
                  "ironwoodValueBalance", "deferredValueBalance")
        before = {field: 10 for field in fields}
        after = {field: 11 for field in fields}
        baseline = {"beforeSnapshot": self._snapshot(before), "nextSnapshot": self._snapshot(after),
                    "next": {"height": 424}, "block": {"hash": "00" * 32}, "combined": "11" * 32,
                    "occurrences": [{"ordinal": 0}]}
        supplied = {field: 50 for field in fields}
        detail = {"stage": "post-history-issued-bounds", "maxMoney": maximum,
                  "coordinates": [{"pool": pool, "value": 51, "moneyRange": True}
                                  for pool in ("transparent", "sprout", "sapling", "orchard", "ironwood", "deferred")],
                  "allIndividualMoneyRange": True, "total": 306, "aggregateExceedsMax": True}
        poison = {"request": {"id": "poison"}, "provider": "lean-staged", "status": "refused", "scope": "completion",
                  "beforeSnapshot": self._snapshot(supplied), "historyTrace": [{"request": {"occurrence": 0}},
                                                                                   {"request": {"occurrence": 1}}],
                  "stateEquality": {"scheme": "State.fields", "initialRetained": True},
                  "completionDetail": detail}
        healthy = {"request": {"id": "healthy"}, "provider": "lean-staged", "status": "ok",
                   "stateEquality": {"scheme": "State.fields", "initialRetained": True, "installed": True}, **baseline}
        followup = {"request": {"id": "followup"}, "provider": "lean-staged", "status": "ok",
                    "stateEquality": {"scheme": "State.fields", "consumedInstalled": True, "installed": True}, **baseline}
        _assert_late_session([poison, healthy, followup], poison_id="poison", healthy_id="healthy",
                             followup_id="followup", baseline=baseline, followup_baseline=baseline,
                             supplied=True, maximum=maximum, label="test-supplied-total")
        poison["completionDetail"]["aggregateExceedsMax"] = False
        with self.assertRaises(QualificationError):
            _assert_late_session([poison, healthy, followup], poison_id="poison", healthy_id="healthy",
                                 followup_id="followup", baseline=baseline, followup_baseline=baseline,
                                 supplied=True, maximum=maximum, label="test-supplied-total")


if __name__ == "__main__":
    unittest.main()
