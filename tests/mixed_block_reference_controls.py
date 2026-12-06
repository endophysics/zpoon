#!/usr/bin/env python3
"""Focused independent checks for the mixed V1--V6 reference and fixtures."""
from __future__ import annotations

from copy import deepcopy
import hashlib
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import mixed_block_cases as fixtures
import mixed_block_reference as reference
import zip229_reference


class MixedBlockReferenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rows = fixtures.cases()
        cls.negative_witnesses = fixtures.validate_cases(cls.rows)
        cls.by_id = {row["id"]: row for row in cls.rows}

    def _result(self, identifier: str) -> dict:
        return reference.evaluate(self.by_id[identifier]["request"])

    def _assert_v6_source_bindings(self, result: dict, request: dict) -> None:
        source = bytes.fromhex(request["sourceHex"])
        for occurrence, transaction in zip(result["occurrences"], result["block"]["transactions"], strict=True):
            if occurrence["format"] != "v6":
                continue
            start, stop = occurrence["span"]
            parsed = zip229_reference.parse(source, start, stop)
            self.assertEqual(parsed.stop, stop)
            self.assertEqual(transaction["version"], 6)
            self.assertEqual(transaction["versionGroupId"], 0xD884B698)
            self.assertEqual(transaction["rawSize"], stop - start)
            self.assertEqual(transaction["hash"], bytes.fromhex(zip229_reference.txid_tree(parsed)["digest"])[::-1].hex())
            self.assertEqual(occurrence["authorizationLeaf"],
                             bytes.fromhex(zip229_reference.authorization_tree(parsed)["digest"])[::-1].hex())
            self.assertEqual(len(transaction["inputs"]), len(parsed.inputs))
            self.assertEqual(len(transaction["outputs"]), len(parsed.outputs))
            self.assertEqual(transaction["saplingBalance"], 0 if parsed.sapling_value_balance is None else
                             int.from_bytes(parsed.sapling_value_balance, "little", signed=True))
            self.assertEqual(transaction["saplingCommitments"], [row.cmu[::-1].hex() for row in parsed.sapling_outputs])
            for name, component in (("orchard", parsed.orchard), ("ironwood", parsed.ironwood)):
                if not component.actions:
                    self.assertNotIn(name, transaction)
                    continue
                assert component.flags is not None and component.value_balance is not None
                assert component.anchor is not None and component.proof is not None
                self.assertEqual(transaction[name], {
                    "enableSpends": bool(component.flags[0] & 1),
                    "enableOutputs": bool(component.flags[0] & 2),
                    "enableCrossAddress": bool(component.flags[0] & 4),
                    "valueBalance": int.from_bytes(component.value_balance, "little", signed=True),
                    "anchor": component.anchor[::-1].hex(),
                    "actions": [{"nullifier": row.nullifier[::-1].hex(), "commitment": row.cmx[::-1].hex()}
                                for row in component.actions],
                    "proofLength": len(component.proof),
                })

    def test_static_identity_set_and_semantic_boundaries(self) -> None:
        self.assertEqual(tuple(self.by_id), fixtures.CASE_IDS)
        self.assertEqual(self.negative_witnesses, fixtures.NEGATIVE_WITNESSES)
        self.assertEqual(fixtures.BOUNDARIES["counts"], [0, 1, 2, 3, 4, 5, 8])
        self.assertEqual(fixtures.BOUNDARIES["offset"], 17)
        self.assertEqual(self.by_id["mixed-count-5-all-formats"]["expected"]["formats"], fixtures.BOUNDARIES["formats"])
        direct = fixtures.requests()
        self.assertEqual([request["id"] for request in direct], [identifier for identifier in fixtures.CASE_IDS
                                                                   if identifier != "mixed-output-ordinal-refusal"])
        self.assertEqual(len({request["job"] for request in direct}), len(direct))
        self.assertTrue(all(set(request) == {"id", "job", "sourceHex", "start", "limit", "parentHistoryRoot"}
                            for request in direct))

    def test_frozen_whole_block_anchors_match_complete_observations(self) -> None:
        self.assertEqual(set(fixtures.EXPECTED_ANCHORS), {
            row["id"] for row in self.rows if row["expected"].get("anchors") is not None
        })
        for identifier, expected in fixtures.EXPECTED_ANCHORS.items():
            with self.subTest(case=identifier):
                result = self._result(identifier)
                actual = {
                    "rawSha256": result["block"]["rawSha256"], "headerHash": result["block"]["hash"],
                    "transactionRoot": result["transactionRoot"], "authorizationRoot": result["authorizationRoot"],
                    "combinedCommitment": result["combinedCommitment"],
                }
                self.assertEqual(actual, self.by_id[identifier]["expected"]["anchors"])

    def test_every_positive_has_exact_complete_occurrences_and_dto_fields(self) -> None:
        required = {"hash", "version", "overwintered", "versionGroupId", "expiryHeight", "rawSize", "lockTime",
                    "inputs", "outputs", "joinSplits", "saplingBalance", "saplingSpends", "saplingCommitments"}
        for row in self.rows:
            if not row["expected"].get("exact"):
                continue
            with self.subTest(case=row["id"]):
                result = reference.evaluate(row["request"])
                self.assertEqual([item["format"] for item in result["occurrences"]], row["expected"]["formats"])
                self.assertEqual(len(result["block"]["transactions"]), row["expected"]["count"])
                self.assertEqual(result["span"][1], row["request"]["limit"])
                for ordinal, (occurrence, transaction) in enumerate(zip(result["occurrences"], result["block"]["transactions"], strict=True)):
                    self.assertEqual(occurrence["ordinal"], ordinal)
                    self.assertEqual(occurrence["txid"], transaction["hash"])
                    self.assertEqual(set(occurrence), {"ordinal", "format", "span", "txid", "authorizationLeaf"})
                    self.assertEqual(set(transaction) >= required, True)
                    if occurrence["format"] in {"v5", "v6"}:
                        self.assertEqual(set(transaction) & {"consensusBranchId", "authDigest"},
                                         {"consensusBranchId", "authDigest"})
                    else:
                        self.assertFalse({"consensusBranchId", "authDigest", "orchard", "ironwood"} & set(transaction))

    def test_header_identity_and_raw_fingerprint_use_different_hex_conventions(self) -> None:
        result = self._result("mixed-count-5-all-formats")
        request = self.by_id["mixed-count-5-all-formats"]["request"]
        source = bytes.fromhex(request["sourceHex"])[request["start"]:request["limit"]]
        header_stop = result["headerSpan"][1] - result["headerSpan"][0]
        header = source[:header_stop]
        raw = hashlib.sha256(source).hexdigest()
        header_raw = hashlib.sha256(hashlib.sha256(header).digest()).digest()
        self.assertEqual(result["block"]["rawSha256"], raw)
        self.assertEqual(result["block"]["hash"], header_raw[::-1].hex())
        self.assertNotEqual(result["block"]["rawSha256"], bytes.fromhex(raw)[::-1].hex())

    def test_effective_v2_raw_words_five_and_six_are_not_flagged_formats(self) -> None:
        result = self._result("mixed-count-5-all-formats")
        occurrence = result["occurrences"][1]
        self.assertEqual(occurrence["format"], "effective-v2")
        source = bytes.fromhex(self.by_id["mixed-count-5-all-formats"]["request"]["sourceHex"])
        self.assertEqual(int.from_bytes(source[occurrence["span"][0]:occurrence["span"][0] + 4], "little"), 5)
        self.assertEqual(result["block"]["transactions"][1]["version"], 5)
        self.assertNotIn("authDigest", result["block"]["transactions"][1])
        unflagged = self._result("mixed-unflagged-v6-effective-v2")
        occurrence = unflagged["occurrences"][1]
        source = bytes.fromhex(self.by_id["mixed-unflagged-v6-effective-v2"]["request"]["sourceHex"])
        self.assertEqual((occurrence["format"], int.from_bytes(source[occurrence["span"][0]:occurrence["span"][0] + 4],
                                                               "little")), ("effective-v2", 6))
        self.assertNotIn("authDigest", unflagged["block"]["transactions"][1])

    def test_positive_orchard_bundle_uses_the_admitted_flag_subset(self) -> None:
        orchard = self._result("mixed-count-5-all-formats")["block"]["transactions"][4]["orchard"]
        self.assertEqual(orchard["enableSpends"], True)
        self.assertEqual(orchard["enableOutputs"], True)
        self.assertEqual(orchard["enableCrossAddress"], False)

    def test_complete_v6_dto_is_bound_to_independently_decoded_source_fields(self) -> None:
        row = self.by_id["mixed-count-1-v6"]
        result = self._result(row["id"])
        self._assert_v6_source_bindings(result, row["request"])
        source = bytes.fromhex(row["request"]["sourceHex"])
        occurrence, dto = result["occurrences"][0], result["block"]["transactions"][0]
        parsed = zip229_reference.parse(source, *occurrence["span"])
        self.assertEqual(dto["inputs"][0], {
            "prevHash": parsed.inputs[0].outpoint[:32][::-1].hex(),
            "index": int.from_bytes(parsed.inputs[0].outpoint[32:], "little"),
            "sequence": int.from_bytes(parsed.inputs[0].sequence, "little"),
            "scriptSig": parsed.inputs[0].script_sig_field[1:].hex(),
        })
        self.assertEqual(dto["outputs"][0], {
            "value": int.from_bytes(parsed.outputs[0].value, "little", signed=True),
            "scriptPubKey": parsed.outputs[0].script_pub_key.hex(),
        })
        self.assertEqual(dto["saplingSpends"], [{
            "anchor": parsed.sapling_anchor[::-1].hex(), "nullifier": parsed.sapling_spends[0].nullifier[::-1].hex(),
        }])
        self.assertEqual(set(dto) & {"orchard", "ironwood"}, {"orchard", "ironwood"})
        self.assertEqual((dto["orchard"]["proofLength"], dto["ironwood"]["proofLength"]), (3, 2))
        repeated = self._result("mixed-count-8-repeated-v6")
        self._assert_v6_source_bindings(repeated, self.by_id["mixed-count-8-repeated-v6"]["request"])
        reassociated = deepcopy(repeated)
        reassociated["block"]["transactions"][5], reassociated["block"]["transactions"][7] = (
            reassociated["block"]["transactions"][7], reassociated["block"]["transactions"][5])
        with self.assertRaises(AssertionError):
            self._assert_v6_source_bindings(reassociated, self.by_id["mixed-count-8-repeated-v6"]["request"])

    def test_authorization_tree_uses_ff_placeholders_leaf_padding_and_raw_child_order(self) -> None:
        result = self._result("mixed-count-3-pre-v5")
        tree = result["referenceLayers"]["authorizationTree"]
        self.assertEqual(tree["leaves"], ["ff" * 32] * 3)
        self.assertEqual(tree["paddedLeaves"][-1], "00" * 32)
        first = tree["parents"][0]["nodes"][0]
        left, right = bytes.fromhex(first["left"])[::-1], bytes.fromhex(first["right"])[::-1]
        self.assertEqual(first["input"], (left + right).hex())
        self.assertEqual(first["digest"], hashlib.blake2b(left + right, digest_size=32, person=b"ZcashAuthDatHash").digest()[::-1].hex())
        singleton = self._result("mixed-count-1-v1")
        self.assertEqual(singleton["authorizationRoot"], "ff" * 32)
        self.assertEqual(singleton["referenceLayers"]["authorizationTree"]["parents"], [])

    def test_tree_shapes_repetition_and_named_observations_are_distinct(self) -> None:
        result = self._result("mixed-count-8-repeated-v5")
        self.assertEqual(len(result["referenceLayers"]["authorizationTree"]["paddedLeaves"]), 8)
        self.assertTrue(result["duplicateTxids"])
        self.assertFalse(result["legacyTailMutated"])
        self.assertEqual(result["occurrences"][4]["txid"], result["occurrences"][6]["txid"])
        self.assertNotEqual(result["occurrences"][5]["txid"], result["occurrences"][7]["txid"])
        self.assertEqual(result["referenceLayers"]["authorizationTree"]["leaves"],
                         result["referenceLayers"]["authorizationTree"]["paddedLeaves"])
        padded = self._result("mixed-count-5-all-formats")["referenceLayers"]["authorizationTree"]["paddedLeaves"]
        self.assertEqual((len(padded), padded.count("00" * 32)), (8, 3))

    def test_v6_leaves_distinguish_real_authorization_odd_parity_and_repeated_ordinals(self) -> None:
        singleton = self._result("mixed-count-1-v6")
        self.assertEqual(singleton["occurrences"][0]["authorizationLeaf"],
                         singleton["block"]["transactions"][0]["authDigest"])
        self.assertNotIn(singleton["occurrences"][0]["authorizationLeaf"], {"00" * 32, "ff" * 32})
        padded = self._result("mixed-v6-nonempty-pools")
        tree = padded["referenceLayers"]["authorizationTree"]
        self.assertEqual((len(tree["leaves"]), len(tree["paddedLeaves"]), tree["paddedLeaves"][-1]), (3, 4, "00" * 32))
        self.assertEqual(tree["leaves"][0], "ff" * 32)
        self.assertTrue(all(leaf not in {"00" * 32, "ff" * 32} for leaf in tree["leaves"][1:]))
        self.assertTrue(padded["referenceLayers"]["transactionMerkle"]["parents"][0]["nodes"][1]["oddDuplicate"])
        self.assertNotEqual(padded["block"]["transactions"][1]["orchard"], padded["block"]["transactions"][2]["orchard"])
        self.assertNotEqual(padded["block"]["transactions"][1]["ironwood"], padded["block"]["transactions"][2]["ironwood"])
        repeated = self._result("mixed-count-8-repeated-v6")
        self.assertEqual(repeated["occurrences"][5]["txid"], repeated["occurrences"][6]["txid"])
        self.assertNotEqual(repeated["occurrences"][6]["txid"], repeated["occurrences"][7]["txid"])
        self.assertNotEqual(repeated["occurrences"][5]["span"], repeated["occurrences"][6]["span"])

    def test_v6_auth_only_proof_change_preserves_effects_and_shifts_later_source_intervals(self) -> None:
        before = self._result("mixed-v6-auth-only-change-before")
        after = self._result("mixed-v6-auth-only-change-after")
        self.assertEqual(before["transactionRoot"], after["transactionRoot"])
        self.assertEqual([item["txid"] for item in before["occurrences"]], [item["txid"] for item in after["occurrences"]])
        self.assertNotEqual(before["authorizationRoot"], after["authorizationRoot"])
        self.assertNotEqual(before["occurrences"][0]["authorizationLeaf"], after["occurrences"][0]["authorizationLeaf"])
        self.assertEqual((before["block"]["transactions"][0]["orchard"]["proofLength"],
                          after["block"]["transactions"][0]["orchard"]["proofLength"]), (1, 4))
        self.assertEqual(after["occurrences"][1]["span"][0] - before["occurrences"][1]["span"][0], 3)
        self._assert_v6_source_bindings(before, self.by_id["mixed-v6-auth-only-change-before"]["request"])
        self._assert_v6_source_bindings(after, self.by_id["mixed-v6-auth-only-change-after"]["request"])

    def test_non_tail_duplicate_is_not_the_historical_tail_mutation(self) -> None:
        result = self._result("mixed-duplicate-not-tail")
        self.assertTrue(result["duplicateTxids"])
        self.assertFalse(result["legacyTailMutated"])
        self.assertEqual(result["occurrences"][0]["txid"], result["occurrences"][1]["txid"])
        self.assertNotEqual(result["occurrences"][1]["txid"], result["occurrences"][2]["txid"])

    def test_auth_only_change_preserves_effect_root_but_changes_authorization_root(self) -> None:
        before = self._result("mixed-auth-only-change-before")
        after = self._result("mixed-auth-only-change-after")
        self.assertEqual(before["transactionRoot"], after["transactionRoot"])
        self.assertEqual([item["txid"] for item in before["occurrences"]], [item["txid"] for item in after["occurrences"]])
        self.assertNotEqual(before["authorizationRoot"], after["authorizationRoot"])
        self.assertNotEqual(before["occurrences"][1]["authorizationLeaf"], after["occurrences"][1]["authorizationLeaf"])

    def test_parent_context_and_zero_terminator_are_bound_to_the_combined_message(self) -> None:
        old = self._result("mixed-parent-context-old")
        new = self._result("mixed-parent-context-new")
        self.assertEqual(old["transactionRoot"], new["transactionRoot"])
        self.assertEqual(old["authorizationRoot"], new["authorizationRoot"])
        self.assertNotEqual(old["combinedCommitment"], new["combinedCommitment"])
        combined = old["referenceLayers"]["combinedCommitment"]
        parent = bytes.fromhex(combined["parentHistoryRoot"])[::-1]
        authorization = bytes.fromhex(old["authorizationRoot"])[::-1]
        self.assertEqual(combined["input"], (parent + authorization + b"\0" * 32).hex())
        wrong_terminator = hashlib.blake2b(parent + authorization + b"\x01" + b"\0" * 31, digest_size=32,
                                           person=b"ZcashBlockCommit").digest()[::-1].hex()
        self.assertNotEqual(old["combinedCommitment"], wrong_terminator)

    def test_offset_exact_binds_original_spans(self) -> None:
        base = self._result("mixed-count-5-all-formats")
        offset = self._result("mixed-offset-exact")
        self.assertEqual(offset["span"][0], fixtures.BOUNDARIES["offset"])
        self.assertEqual(offset["transactionRoot"], base["transactionRoot"])
        self.assertEqual(offset["block"]["rawSha256"], base["block"]["rawSha256"])
        self.assertGreater(offset["headerSpan"][0], 0)
        request = self.by_id["mixed-offset-exact"]["request"]
        self.assertEqual(len(bytes.fromhex(request["sourceHex"])) - request["limit"], 2)
        v6_base = self._result("mixed-legacy-v5-v6")
        v6_offset = self._result("mixed-v6-offset-exact")
        self.assertEqual(v6_offset["block"], v6_base["block"])
        self.assertEqual(v6_offset["span"][0], fixtures.BOUNDARIES["offset"])
        self.assertEqual([item["span"][0] - fixtures.BOUNDARIES["offset"] for item in v6_offset["occurrences"]],
                         [item["span"][0] for item in v6_base["occurrences"]])
        self._assert_v6_source_bindings(v6_offset, self.by_id["mixed-v6-offset-exact"]["request"])

    def test_refusals_are_prehash_and_modelled_individually(self) -> None:
        for identifier in ("mixed-count-0-empty", "mixed-trailing-refusal", "mixed-late-malformed-refusal",
                           "mixed-v6-malformed-refusal", "mixed-v6-late-malformed-refusal",
                           "mixed-v6-unknown-group-refusal", "mixed-v5-dto-refusal",
                           "mixed-v6-orchard-dto-refusal", "mixed-v6-ironwood-dto-refusal",
                           "mixed-nested-noncanonical-compact"):
            row = self.by_id[identifier]
            failure = row["expected"]["failure"]
            expected = tuple(failure["reference"])
            with self.subTest(case=identifier), patch.object(reference, "_sha256d", side_effect=AssertionError("hashed")), \
                    patch.object(reference, "_blake", side_effect=AssertionError("hashed")), \
                    patch.object(reference.hashlib, "sha256", side_effect=AssertionError("hashed")):
                with self.assertRaises(reference.ReferenceError) as raised:
                    reference.evaluate(row["request"])
            self.assertEqual((raised.exception.kind, raised.exception.code), expected)
            self.assertEqual(raised.exception.ordinal, failure.get("ordinal"))
            if "witness" in failure:
                self.assertEqual(raised.exception.witness, failure["witness"])

    def test_negative_witnesses_bind_original_prefix_and_failure_sites(self) -> None:
        for identifier, expected in fixtures.NEGATIVE_WITNESSES.items():
            with self.subTest(case=identifier):
                row = self.by_id[identifier]
                self.assertEqual(fixtures.validate_negative_case(row), expected)
                self.assertEqual(expected["ordinal"], row["expected"]["failure"]["ordinal"])
        wrong_group = self.by_id["mixed-v6-unknown-group-refusal"]["request"]
        end_of_selector = 155 + 8
        short = {**wrong_group, "limit": end_of_selector}
        with self.assertRaises(reference.ReferenceError) as raised:
            reference.evaluate(short)
        self.assertEqual((raised.exception.kind, raised.exception.code, raised.exception.ordinal),
                         ("source", "truncated", None))
        malformed = fixtures.NEGATIVE_WITNESSES["mixed-v6-late-malformed-refusal"]["failure"]
        self.assertEqual(malformed, {
            "format": "v6", "envelope": {"versionWord": 0x80000006, "groupId": 0xD884B698},
            "field": "consensusBranchId", "offset": 4643, "available": 2, "required": 4,
        })
        orchard = fixtures.NEGATIVE_WITNESSES["mixed-v6-orchard-dto-refusal"]["failure"]
        ironwood = fixtures.NEGATIVE_WITNESSES["mixed-v6-ironwood-dto-refusal"]["failure"]
        self.assertEqual((orchard["field"], orchard["raw"], ironwood["field"], ironwood["raw"]),
                         ("orchardFlags", "08", "ironwoodFlags", "08"))
        self.assertEqual([row["format"] for row in fixtures.NEGATIVE_WITNESSES[
            "mixed-v6-orchard-dto-refusal"]["validOccurrences"]], ["v5", "v6"])

    def test_negative_witnesses_reject_rotated_early_failures(self) -> None:
        for identifier in ("mixed-late-malformed-refusal", "mixed-v6-orchard-dto-refusal",
                           "mixed-v6-ironwood-dto-refusal"):
            expected = fixtures.NEGATIVE_WITNESSES[identifier]
            row = self.by_id[identifier]
            raw = bytes.fromhex(row["request"]["sourceHex"])
            count_stop = expected["countSpan"][1]
            prefix_stop = expected["validOccurrences"][-1]["span"][1]
            rotated = raw[:count_stop] + raw[prefix_stop:] + raw[count_stop:prefix_stop]
            request = {**deepcopy(row["request"]), "sourceHex": rotated.hex(), "limit": len(rotated)}
            with self.subTest(case=identifier):
                actual = reference.refusal_witness(request)
                self.assertEqual(actual["ordinal"], 0)
                self.assertEqual(actual["validOccurrences"], [])
                self.assertNotEqual(actual, expected)
                with self.assertRaisesRegex(ValueError, "valid prefix differs"):
                    fixtures.validate_negative_case({**row, "request": request})

    def test_nested_noncanonical_compact_is_distinct_from_late_truncation(self) -> None:
        noncanonical = fixtures.NEGATIVE_WITNESSES["mixed-nested-noncanonical-compact"]
        self.assertEqual(noncanonical["ordinal"], 0)
        self.assertEqual(noncanonical["code"], "noncanonical-compact")
        self.assertEqual(noncanonical["failure"], {
            "format": "v1", "field": "transparentInputCount", "offset": 149, "raw": "fd0000",
        })
        self.assertNotEqual(noncanonical["code"],
                            fixtures.NEGATIVE_WITNESSES["mixed-late-malformed-refusal"]["code"])

    def test_leading_zero_fingerprint_is_raw_and_distinct_from_header_identity(self) -> None:
        row = self.by_id["mixed-fingerprint-leading-zero"]
        result = self._result(row["id"])
        anchors = row["expected"]["anchors"]
        self.assertEqual(result["block"]["rawSha256"], anchors["rawSha256"])
        self.assertEqual(result["block"]["hash"], anchors["headerHash"])
        self.assertTrue(result["block"]["rawSha256"].startswith("00"))
        raw = bytes.fromhex(row["request"]["sourceHex"])
        self.assertNotEqual(raw, raw[::-1])
        self.assertNotEqual(bytes.fromhex(result["block"]["rawSha256"]),
                            bytes.fromhex(result["block"]["rawSha256"])[::-1])
        self.assertNotEqual(bytes.fromhex(result["block"]["hash"]),
                            bytes.fromhex(result["block"]["hash"])[::-1])
        self.assertNotEqual(result["block"]["rawSha256"], result["block"]["hash"])

    def test_trace_is_grouped_raw_and_reuses_a_computed_observation(self) -> None:
        null_request = self.by_id["mixed-count-5-all-formats"]["request"]
        parent_request = self.by_id["mixed-parent-context-old"]["request"]
        computed = reference.evaluate(null_request)
        null_trace, parent_trace = reference.expected_trace(null_request, computed), reference.expected_trace(parent_request)
        self.assertEqual(null_trace[0]["requests"][0]["stage"], "blockFingerprint")
        self.assertEqual(null_trace[1]["requests"][0]["stage"], "blockHeader:first")
        self.assertEqual(null_trace[2]["requests"][0]["stage"], "blockHeader:second")
        self.assertEqual(reference.combined_trace(null_request, computed), [])
        self.assertFalse(any(item["stage"] == "blockCommitment" for batch in null_trace for item in batch["requests"]))
        self.assertEqual(parent_trace[-1]["requests"][0]["stage"], "blockCommitment")
        for batch in parent_trace:
            self.assertEqual(len(batch["requests"]), len(batch["replies"]))
            for request, reply in zip(batch["requests"], batch["replies"], strict=True):
                self.assertEqual(reply, {**request, "digest": reply["digest"]})
                self.assertEqual(len(reply["digest"]), 64)
                if "personalization" in request:
                    self.assertEqual(len(request["personalization"]), 32)
        stale = {**computed, "span": [0, 0]}
        with self.assertRaises(reference.ReferenceError) as raised:
            reference.expected_trace(null_request, stale)
        self.assertEqual((raised.exception.kind, raised.exception.code), ("request", "computed-association"))

    def test_v6_blake_transport_version_is_explicit_while_v5_and_sha_stay_legacy(self) -> None:
        request = self.by_id["mixed-legacy-v5-v6"]["request"]
        trace = reference.expected_trace(request)
        requests = [item for batch in trace for item in batch["requests"]]
        v5 = [item for item in requests if item.get("occurrence") == 1 and item["stage"].startswith("v5")]
        v6 = [item for item in requests if item.get("occurrence") in {2, 3}]
        self.assertTrue(v5)
        self.assertTrue(v6)
        self.assertTrue(all("version" not in item for item in v5))
        self.assertTrue(all(item.get("version") == 6 for item in v6))
        self.assertTrue(any(item["stage"] == "v5Header" and item["occurrence"] == 3 for item in v6))
        self.assertTrue(all("version" not in item for item in requests if "occurrence" not in item))

    def test_pinned_public_native_overlap_is_eligible_but_not_contextual_admission(self) -> None:
        row, = fixtures.native_overlap_cases(ROOT)
        self.assertEqual(row["expected"]["native"]["expectation"], "eligible")
        self.assertEqual(row["expected"]["native"]["scope"], "projection and roots only; not contextual admission")
        result = reference.evaluate(row["request"])
        self.assertEqual([entry["format"] for entry in result["occurrences"]], ["v5", "v5"])


if __name__ == "__main__":
    unittest.main()
