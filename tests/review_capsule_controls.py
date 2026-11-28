#!/usr/bin/env python3
"""Exercise portable-capsule snapshot consistency without retained artifacts."""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_review_capsule as capsule


class ReviewCapsuleControls(unittest.TestCase):
    activation_height = 480
    height = activation_height - 1
    nu7_height = activation_height + 120
    tip = "ab" * 32

    @classmethod
    def consistent_snapshot(cls, *, height: int | None = None, era: str = "nu6_3",
                            nsm_value_balance: int = 17, transparent_value_balance: int = 0,
                            deferred_value_balance: int = 4_350_000_000) -> dict:
        height = cls.height if height is None else height
        state = {
            "era": era,
            "height": height,
            "tip": cls.tip,
            "chainWork": "50959",
            "transparentValueBalance": transparent_value_balance,
            "sproutValueBalance": 0,
            "saplingValueBalance": 0,
            "orchardValueBalance": 0,
            "deferredValueBalance": deferred_value_balance,
            "nsmValueBalance": nsm_value_balance,
            "ironwoodRoot": "cd" * 32,
            "ironwoodLeafCount": 3,
            "ironwoodValueBalance": 95_476_111,
        }
        components = [
            {"component": name, "sha256": f"{index + 1:064x}"}
            for index, name in enumerate((
                "headers", "utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors",
                "saplingNullifiers", "historyPeaks", "prefix",
                "orchardAnchors", "orchardNullifiers", "ironwoodAnchors", "ironwoodNullifiers",
            ))
        ]
        counts = [min(height + 1, 113), 1_100, 5, 8, 110, 2, 2, height + 1, 13, 16, 4, 3]
        identity = {
            field: state[field]
            for field in (
                "height", "tip", "chainWork", "deferredValueBalance", "nsmValueBalance",
                "ironwoodRoot", "ironwoodLeafCount", "ironwoodValueBalance",
            )
        }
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

    @classmethod
    def consistent_nu7_snapshot(cls) -> dict:
        return cls.consistent_snapshot(height=cls.nu7_height, era="nu7", nsm_value_balance=91)


    @classmethod
    def nu7_comparison(cls, *, height: int, tip: str, event_order: int, era: str = "nu7",
                       nsm_value_balance: int = 91, stored_nsm_value_balance: int | None = None,
                       transparent_value_balance: int = 0, deferred_value_balance: int = 4_350_000_000) -> dict:
        snapshot = cls.consistent_snapshot(
            height=height, era=era, nsm_value_balance=nsm_value_balance,
            transparent_value_balance=transparent_value_balance, deferred_value_balance=deferred_value_balance)
        snapshot["eventOrder"] = event_order
        snapshot["state"]["tip"] = tip
        for source in snapshot["snapshots"]:
            receipt = source["snapshot"]
            receipt["identity"]["height"] = height
            receipt["identity"]["tip"] = tip
            receipt["counts"][0] = min(height + 1, capsule.HISTORICAL_HEADER_CACHE_CAPACITY)
            receipt["counts"][7] = height + 1
        stored = nsm_value_balance if stored_nsm_value_balance is None else stored_nsm_value_balance
        snapshot["storedNsmValueBalances"] = {"candidate": stored, "canopy-reference": stored}
        return snapshot

    @staticmethod
    def write_json(path: Path, value) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode())

    @staticmethod
    def write_records(path: Path, rows: list[dict]) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"".join(
            json.dumps(row, sort_keys=True, separators=(",", ":")).encode() + b"\n" for row in rows))

    @staticmethod
    def write_framed_exchange(request_path: Path, response_path: Path, frames_path: Path,
                              requests: list[dict], replies: list[dict]) -> None:
        request_path.parent.mkdir(parents=True, exist_ok=True)
        encoded = {
            "request": [json.dumps(row, sort_keys=True, separators=(",", ":")).encode() for row in requests],
            "response": [json.dumps(row, sort_keys=True, separators=(",", ":")).encode() for row in replies],
        }
        request_path.write_bytes(b"".join(row + b"\n" for row in encoded["request"]))
        response_path.write_bytes(b"".join(row + b"\n" for row in encoded["response"]))
        frames, offsets = [], {"request": 0, "response": 0}
        for request, response in zip(encoded["request"], encoded["response"], strict=True):
            for direction, payload in (("request", request), ("response", response)):
                frames.append({"direction": direction, "sequence": len(frames) + 1, "offset": offsets[direction],
                               "bytes": len(payload), "sha256": hashlib.sha256(payload).hexdigest()})
                offsets[direction] += len(payload) + 1
        ReviewCapsuleControls.write_json(frames_path, frames)

    @staticmethod
    def write_exchange(root: Path, role: str, mode: str, requests: list[dict], replies: list[dict]) -> None:
        base = root / "cases" / role
        ReviewCapsuleControls.write_framed_exchange(
            base / f"{mode}.stdin.jsonl", base / f"{mode}.stdout.jsonl", base / f"{mode}.frames.json",
            requests, replies)

    @classmethod
    def selected_nu7_capsule(cls, root: Path) -> str:
        profiles = {}
        for profile_role, profile_id in capsule.NU7_PROFILE_ROLES.items():
            path = root / "profiles" / f"{profile_role}.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((capsule.ROOT / "profiles" / f"{profile_id}.json").read_bytes())
            profiles[profile_role] = {"profileId": profile_id, **capsule._file(path)}
        primary_parent, funding_parent = f"{1001:064x}", f"{1002:064x}"
        heights = {
            "activation": (480, f"{1003:064x}"),
            "fee": (482, primary_parent),
            "primary-repair": (482, primary_parent),
            "reissuance": (600, f"{1004:064x}"),
            "reject": (482, primary_parent),
            "funding": (498, funding_parent),
            "funding-repair": (498, funding_parent),
        }
        accepted_roles = {"activation", "primary-repair", "reissuance", "funding-repair"}
        kinds = {
            "activation": "block",
            "fee": "consensus_control",
            "primary-repair": "nu7_control_repair",
            "reissuance": "block",
            "reject": "consensus_control",
            "funding": "consensus_control",
            "funding-repair": "nu7_control_repair",
        }
        def primary_transactions(coinbase_value: int) -> list[dict]:
            return [
                {"version": 6, "consensusBranchId": 0x77190AD9,
                 "outputs": [{"scriptPubKey": "76a914" + "56" * 20 + "88ac", "value": coinbase_value}]},
                {"version": 5, "consensusBranchId": 0x77190AD9, "inputs": [],
                 "outputs": [{"scriptPubKey": "76a914" + "78" * 20 + "88ac", "value": 2_170_138}],
                 "saplingBalance": 0, "orchard": {"valueBalance": 2_170_139}, "ironwood": None, "joinSplits": []},
                {"version": 5, "consensusBranchId": 0x77190AD9, "inputs": [{"prevHash": "00" * 32, "index": 0}],
                 "outputs": [{"scriptPubKey": "76a914" + "9a" * 20 + "88ac", "value": 4_340_276}],
                 "saplingBalance": 0, "orchard": None, "ironwood": None, "joinSplits": []},
            ]
        selection, case_data = {}, {}
        case_orders = {
            "activation": 11, "fee": 21, "reject": 31, "primary-repair": 41,
            "funding": 61, "funding-repair": 71, "reissuance": 91,
        }
        parent_event_orders = {"activation": 10, "primary-repair": 15, "funding-repair": 55, "reissuance": 90}
        for index, role in enumerate(capsule.NU7_CASE_ROLES, 1):
            profile_role = capsule.NU7_CASE_PROFILES[role]
            profile = profiles[profile_role]
            raw = f"selected NU7 {role}".encode()
            raw_sha256 = hashlib.sha256(raw).hexdigest()
            height, parent = heights[role]
            accepted = role in accepted_roles
            block_hash = f"{2000 + index:064x}" if accepted else None
            block = {
                "rawSha256": raw_sha256,
                "parentHash": parent,
                "hash": block_hash or f"{3000 + index:064x}",
                "transactions": [],
            }
            jobs, receipts = [], []
            job = lambda kind, tx_index, previous_outputs=None: {
                "height": height, "parentHash": parent, "blockHash": block["hash"], "rawSha256": raw_sha256,
                "profileSha256": profile["sha256"], "kind": kind, "txIndex": tx_index,
                "previousOutputs": previous_outputs or [],
            }
            if role == "fee":
                block["transactions"] = primary_transactions(104_166_668)
            elif role == "primary-repair":
                prior = {"scriptPubKey": "76a914" + "34" * 20 + "88ac", "value": 4_340_277}
                block["transactions"] = primary_transactions(104_166_667)
                jobs = [job(0, 0), job(1, 0), job(1, 1), job(11, 1), job(1, 2, [prior])]
                receipts = [{"job": current, "ok": True, "code": "ok"} for current in jobs]
            elif role in {"activation", "reissuance"}:
                value = 104_166_666 if role == "activation" else 104_166_687
                block["transactions"] = [{
                    "version": 6, "consensusBranchId": 0x77190AD9,
                    "outputs": [{"scriptPubKey": "76a914" + "56" * 20 + "88ac", "value": value}],
                }]
                jobs = [job(0, 0)]
                receipts = [{"job": jobs[0], "ok": True, "code": "ok"}]
            elif role in {"funding", "funding-repair"}:
                script = "76a914" + "7b" * 20 + "88ac" if accepted else "a914" + "73" * 20 + "87"
                direct = {"scriptPubKey": script, "value": 8_333_334}
                block["transactions"] = [{
                    "version": 6, "consensusBranchId": 0x77190AD9,
                    "outputs": [{"scriptPubKey": "76a914" + "56" * 20 + "88ac", "value": 83_333_351}, direct],
                }]
                jobs = [job(0, 0)]
                receipts = [{"job": jobs[0], "ok": True, "code": "ok"}]
            elif role == "reject":
                block["transactions"] = [{}, {}, {
                    "version": 5, "consensusBranchId": 0x77190AD9, "inputs": [{}],
                }]
                jobs = [job(1, job_index) for job_index in (0, 1, 0, 1, 2)]
                receipts = [{"job": current, "ok": True, "code": "ok"} for current in jobs[:4]]
                receipts.append({"job": jobs[4], "ok": False, "code": "script"})
            response = {"outcome": "accepted" if accepted else "rejected"}
            if accepted:
                response.update(height=height, blockHash=block_hash)
            else:
                stage, reason = {"fee": ("prepare", "subsidy"), "reject": ("finalize", "native_invalid"),
                                 "funding": ("finalize", "funding")}[role]
                response.update(stage=stage, reasonCode=reason)
            case_order = case_orders[role]
            if accepted:
                parent_kwargs, child_kwargs = {}, {}
                event_label = "nu7-mixed-shielded-budget-before" if role == "primary-repair" else "accepted"
                if role == "activation":
                    parent_kwargs = {
                        "era": "nu6_3", "nsm_value_balance": 20_001, "stored_nsm_value_balance": 0,
                        "transparent_value_balance": 1,
                    }
                    child_kwargs = {
                        "nsm_value_balance": 20_001, "stored_nsm_value_balance": 20_001,
                        "transparent_value_balance": 104_166_667,
                    }
                elif role == "primary-repair":
                    parent_kwargs = {"nsm_value_balance": 20_001, "transparent_value_balance": 1}
                    child_kwargs = {"nsm_value_balance": 20_002, "transparent_value_balance": 104_166_666}
                elif role == "reissuance":
                    parent_kwargs = {"nsm_value_balance": 26_002, "transparent_value_balance": 1}
                    child_kwargs = {"nsm_value_balance": 25_981, "transparent_value_balance": 104_166_688}
                elif role == "funding-repair":
                    parent_kwargs = {
                        "nsm_value_balance": 25_750, "transparent_value_balance": 1, "deferred_value_balance": 7,
                    }
                    child_kwargs = {
                        "nsm_value_balance": 25_729, "transparent_value_balance": 91_666_686,
                        "deferred_value_balance": 12_500_009,
                    }
                comparisons = [
                    {"label": "parent", "eventLabel": "accepted", "snapshot": cls.nu7_comparison(
                        height=height - 1, tip=parent, event_order=parent_event_orders[role], **parent_kwargs)},
                    {"label": "accepted", "eventLabel": event_label, "snapshot": cls.nu7_comparison(
                        height=height, tip=block_hash, event_order=case_order + 1, **child_kwargs)},
                ]
            else:
                control = capsule.NU7_ROLE_CONTROLS[role]
                parent_kwargs = (
                    {"nsm_value_balance": 25_750, "transparent_value_balance": 1, "deferred_value_balance": 7}
                    if role == "funding" else {"nsm_value_balance": 20_001, "transparent_value_balance": 1})
                comparisons = [
                    {"label": "before", "eventLabel": f"{control}-before", "snapshot": cls.nu7_comparison(
                        height=height - 1, tip=parent, event_order=case_order - 1, **parent_kwargs)},
                    {"label": "after", "eventLabel": f"{control}-after", "snapshot": cls.nu7_comparison(
                        height=height - 1, tip=parent, event_order=case_order + 1, **parent_kwargs)},
                ]
            original = {
                "height": height, "parentHash": parent, "blockHash": block_hash,
                "rawSha256": raw_sha256, "bytes": len(raw),
            }
            case = {
                "schemaVersion": capsule.NU7_SCHEMA_VERSION, "role": role,
                "profile": {"profileId": profile["profileId"], "profileSha256": profile["sha256"]},
                "eventOrder": case_order, "eventKind": kinds[role], "referenceCommit": accepted,
                "original": original,
                "candidate": {"response": response, "receipts": receipts},
                "reference": {"source": capsule.NU7_SOURCE, "response": copy.deepcopy(response)},
                "comparisons": comparisons,
            }
            if role in capsule.NU7_REPAIR_ROLES:
                negative = case_data[capsule.NU7_REPAIR_ROLES[role]]
                case["repairOf"] = {
                    "role": capsule.NU7_REPAIR_ROLES[role],
                    "control": capsule.NU7_ROLE_CONTROLS[capsule.NU7_REPAIR_ROLES[role]],
                    "height": negative["original"]["height"], "parentHash": negative["original"]["parentHash"],
                    "rawSha256": negative["original"]["rawSha256"],
                }
            if role in capsule.NU7_ACCEPTED_ROLES:
                profile_document = json.loads((root / "profiles" / f"{profile_role}.json").read_bytes())
                case["accounting"] = capsule._nu7_accounting(
                    profile_document, None, role, original, block, receipts, comparisons)
            if role == "primary-repair":
                case["acceptedLedgerObservation"] = {
                    "rawBoundProjection": block,
                    "primitiveReceipts": receipts,
                    "ordinaryTransparentScriptReceiptIndexes": [4],
                    "signedTransactionIndexes": [1],
                    "nativeSuppliedMonetaryState": False,
                }
            path = root / "cases" / f"{role}.raw"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
            cls.write_json(root / "cases" / f"{role}.json", case)
            if role in capsule.NU7_NATIVE_ROLES:
                cls.write_exchange(root, role, "native",
                                   [{"schemaVersion": 2, "command": "project", "rawBlock": raw.hex()},
                                    {"schemaVersion": 2, "command": "execute", "jobs": jobs}],
                                   [{"outcome": "ok", "block": block}, {"outcome": "ok", "receipts": receipts}])
                cls.write_exchange(root, role, "worker",
                                   [{"schemaVersion": 2, "command": "prepare", "block": block, "receivedAt": 0},
                                    {"schemaVersion": 2, "command": "finalize", "receipts": receipts}],
                                   [{"outcome": "prepared", "jobs": jobs}, response])
            else:
                cls.write_exchange(root, role, "worker",
                                   [{"schemaVersion": 2, "command": "prepare", "block": block, "receivedAt": 0}],
                                   [response])
            cls.write_exchange(root, role, "reference",
                               [{"schemaVersion": 2, "command": "validate", "rawBlock": raw.hex(), "commit": accepted}],
                               [copy.deepcopy(response)])
            selection[role] = {"profile": profile_role, "eventOrder": case_order,
                               **{key: original[key] for key in ("height", "parentHash", "blockHash", "rawSha256")}}
            case_data[role] = {"raw": raw, "block": block, "jobs": jobs, "receipts": receipts, "original": original}
        reject = case_data["reject"]
        wire = [
            {"schemaVersion": 2, "command": "project", "rawBlock": reject["raw"].hex()},
            {"schemaVersion": 2, "command": "execute", "jobs": reject["jobs"]},
            {"schemaVersion": 2, "command": "close"},
        ]
        original = [
            {"outcome": "ok", "block": reject["block"]},
            {"outcome": "ok", "receipts": reject["receipts"]},
            {"schemaVersion": 2, "outcome": "closed"},
        ]
        repaired = copy.deepcopy(reject["receipts"])
        repaired[4] = {"job": reject["jobs"][4], "ok": True, "code": "ok"}
        candidate = [original[0], {"outcome": "ok", "receipts": repaired}, original[2]]
        mutation = root / "mutation"
        cls.write_framed_exchange(
            mutation / "wire.stdin.jsonl", mutation / "original.stdout.jsonl", mutation / "original.frames.json",
            wire, original)
        cls.write_records(mutation / "baseline.stdout.jsonl", original)
        cls.write_records(mutation / "candidate.stdout.jsonl", candidate)
        cls.write_records(mutation / "postflight.stdout.jsonl", original)
        source = capsule.ROOT / capsule.NU7_NATIVE_MUTATION.edit.path
        before = source.read_text()
        after = capsule.apply_rust_edit(before, capsule.NU7_NATIVE_MUTATION.edit)
        patch = "".join(capsule.unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                             f"a/{capsule.NU7_NATIVE_MUTATION.edit.path}",
                                             f"b/{capsule.NU7_NATIVE_MUTATION.edit.path}"))
        (mutation / "patch.diff").write_text(patch)
        receipt = {
            "schemaVersion": capsule.NU7_SCHEMA_VERSION,
            "scope": capsule.NU7_NATIVE_MUTATION_SCOPE,
            "id": capsule.NU7_NATIVE_MUTATION.id,
            "direction": capsule.REJECT_TO_ACCEPT,
            "profile": {"profileId": profiles["primary"]["profileId"], "profileSha256": profiles["primary"]["sha256"]},
            "sourceFile": {"path": capsule.NU7_NATIVE_MUTATION.edit.path, **capsule._file(source)},
            "programs": {
                "baseline": {"bytes": 1, "sha256": "01" * 32},
                "mutant": {"bytes": 1, "sha256": "02" * 32},
            },
            "raw": {"bytes": len(reject["raw"]), "sha256": hashlib.sha256(reject["raw"]).hexdigest()},
            "selectedJob": reject["jobs"][4],
            "targetIndex": 4,
            "expectedReceipt": reject["receipts"][4],
            "expectedMutantReceipt": repaired[4],
            "patch": capsule._file(mutation / "patch.diff"),
            "changes": [{
                "path": capsule.NU7_NATIVE_MUTATION.edit.path,
                "before": capsule._file(source)["sha256"],
                "after": hashlib.sha256(after.encode()).hexdigest(),
            }],
            "baselineRustSha256": "03" * 32,
            "mutantRustSha256": "04" * 32,
        }
        cls.write_json(mutation / "receipt.json", receipt)
        cls.write_json(root / "selection.json", {
            "schemaVersion": capsule.NU7_SCHEMA_VERSION, "profiles": capsule.NU7_PROFILE_ROLES, "cases": selection,
            "nativeMutation": {
                "id": capsule.NU7_NATIVE_MUTATION.id, "profile": "primary",
                "height": capsule.NU7_NATIVE_MUTATION.height, "rawSha256": receipt["raw"]["sha256"],
                "targetIndex": capsule.NU7_NATIVE_MUTATION.control_receipt_index,
            },
            "publicParameterLedger": {"constructed": True},
        })
        digest = cls.seal_selected_nu7_capsule(root, profiles)
        capsule.verify_nu7(root, digest)
        return digest

    @staticmethod
    def seal_selected_nu7_capsule(root: Path, profiles: dict | None = None) -> str:
        if profiles is None:
            profiles = {
                role: {"profileId": profile_id, **capsule._file(root / "profiles" / f"{role}.json")}
                for role, profile_id in capsule.NU7_PROFILE_ROLES.items()
            }
        ReviewCapsuleControls.write_json(root / "manifest.json", {
            "schemaVersion": capsule.NU7_SCHEMA_VERSION, "profiles": profiles,
            "sourceSha256": capsule.source_closure(capsule.ROOT),
            "contractSha256": capsule.read_contract(capsule.ROOT / "requirements/current-contract.json")["digest"],
            "scope": capsule.NU7_CAPSULE_SCOPE,
            "origins": {
                "boundedObservationSha256": "01" * 32,
                "primaryEventsSha256": "02" * 32,
                "fundingEventsSha256": "03" * 32,
                "adversarialCampaignSha256": "04" * 32,
                "nativeMutationReportSha256": "05" * 32,
            },
            "files": {name: capsule._file(root / name) for name in capsule.NU7_FILES},
        })
        return capsule.sha256(root / "manifest.json")
    def assert_snapshot_inconsistent(self, snapshot: dict, diagnostic: str, *, height: int | None = None) -> None:
        with self.assertRaisesRegex(ValueError, f"snapshot consistency: {diagnostic}"):
            capsule._verify_snapshot(snapshot, self.height if height is None else height, self.tip)

    def test_known_consistent_nu63_activation_predecessor_passes(self):
        capsule._verify_snapshot(self.consistent_snapshot(), self.height, self.tip)

    def test_nu7_shape_passes_with_full_retained_header_context(self):
        snapshot = self.consistent_nu7_snapshot()
        self.assertEqual(snapshot["snapshots"][0]["snapshot"]["counts"][0], 113)
        capsule._verify_snapshot(snapshot, self.nu7_height, self.tip)

    def test_peer_component_digest_disagreement_fails(self):
        snapshot = self.consistent_nu7_snapshot()
        reference = snapshot["snapshots"][1]["snapshot"]
        reference["componentSha256"][-1]["sha256"] = "0" * 64
        self.assert_snapshot_inconsistent(snapshot, "ironwoodNullifiers digest differs", height=self.nu7_height)

    def test_duplicate_component_cannot_hide_missing_ironwood_nullifiers(self):
        snapshot = self.consistent_nu7_snapshot()
        for source in snapshot["snapshots"]:
            components = source["snapshot"]["componentSha256"]
            components[-1] = copy.deepcopy(components[0])
        self.assert_snapshot_inconsistent(
            snapshot, "candidate components are not the canonical historical inventory and order",
            height=self.nu7_height)

    def test_reserve_scalar_must_match_both_identities(self):
        for index, source in enumerate(("candidate", "canopy-reference")):
            with self.subTest(source=source):
                snapshot = self.consistent_nu7_snapshot()
                snapshot["snapshots"][index]["snapshot"]["identity"]["nsmValueBalance"] += 1
                self.assert_snapshot_inconsistent(
                    snapshot, f"{source} identity disagrees with the scalar state", height=self.nu7_height)

    def test_missing_logical_reserve_fails(self):
        snapshot = self.consistent_nu7_snapshot()
        del snapshot["state"]["nsmValueBalance"]
        self.assert_snapshot_inconsistent(
            snapshot, "scalar state omits a canonical identity field", height=self.nu7_height)

    def test_legacy_28_header_cache_fails(self):
        snapshot = self.consistent_nu7_snapshot()
        for source in snapshot["snapshots"]:
            source["snapshot"]["counts"][0] = 28
        self.assert_snapshot_inconsistent(
            snapshot, "candidate header or prefix count disagrees with the height", height=self.nu7_height)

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

    def test_selected_nu7_capsule_rejects_reselected_peer_component_digest(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/activation.json")
            case["comparisons"][0]["snapshot"]["snapshots"][1]["snapshot"]["componentSha256"][-1]["sha256"] = "0" * 64
            self.write_json(root / "cases/activation.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "ironwoodNullifiers digest differs"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_reselected_duplicate_namespace(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/activation.json")
            for source in case["comparisons"][0]["snapshot"]["snapshots"]:
                components = source["snapshot"]["componentSha256"]
                components[-1] = copy.deepcopy(components[0])
            self.write_json(root / "cases/activation.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "candidate components are not the canonical historical inventory and order"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_reselected_contradictory_scalar(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/activation.json")
            case["comparisons"][0]["snapshot"]["state"]["nsmValueBalance"] += 1
            self.write_json(root / "cases/activation.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "candidate identity disagrees with the scalar state"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_reselected_duplicate_source(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/activation.json")
            snapshots = case["comparisons"][0]["snapshot"]["snapshots"]
            snapshots.append(copy.deepcopy(snapshots[0]))
            self.write_json(root / "cases/activation.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "expected one ordered candidate and canopy reference"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_reselected_native_mutation_raw(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            wire = capsule.records((root / "mutation/wire.stdin.jsonl").read_bytes())
            wire[0]["rawBlock"] = "00"
            original = capsule.records((root / "mutation/original.stdout.jsonl").read_bytes())
            self.write_framed_exchange(
                root / "mutation/wire.stdin.jsonl", root / "mutation/original.stdout.jsonl",
                root / "mutation/original.frames.json", wire, original)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "original exchange changed its raw request"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_missing_primary_positive_fee_repair(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            selection = capsule._json(root / "selection.json")
            del selection["cases"]["primary-repair"]
            self.write_json(root / "selection.json", selection)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "NU7 capsule selection is not canonical"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_primary_repair_substituted_by_fee_negative(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            selection = capsule._json(root / "selection.json")
            selection["cases"]["primary-repair"] = copy.deepcopy(selection["cases"]["fee"])
            self.write_json(root / "selection.json", selection)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "primary-repair: selected index differs"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_primary_repair_from_unrelated_parent(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/primary-repair.json")
            case["repairOf"]["parentHash"] = "ff" * 32
            self.write_json(root / "cases/primary-repair.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "primary-repair: repair is not paired"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_contradictory_primary_fee_accounting(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/primary-repair.json")
            case["accounting"]["minerShare"] += 1
            self.write_json(root / "cases/primary-repair.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "primary-repair: exported accounting is not derived"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_fee_parent_snapshot_substitution(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/fee.json")
            for comparison in case["comparisons"]:
                snapshot = comparison["snapshot"]
                snapshot["state"]["nsmValueBalance"] = 20_000
                snapshot["storedNsmValueBalances"] = {"candidate": 20_000, "canopy-reference": 20_000}
                for source in snapshot["snapshots"]:
                    source["snapshot"]["identity"]["nsmValueBalance"] = 20_000
            self.write_json(root / "cases/fee.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "primary-repair: rejected control is not causally bound"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_fee_overclaim_substitution(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            requests, responses = capsule._nu7_exchange(root, "fee", "worker")
            requests[0]["block"]["transactions"][0]["outputs"][0]["value"] -= 1
            self.write_exchange(root, "fee", "worker", requests, responses)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "primary-repair: gross-fee rejection does not overclaim"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_primary_ledger_observation_substitution(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/primary-repair.json")
            case["acceptedLedgerObservation"]["signedTransactionIndexes"] = [2]
            self.write_json(root / "cases/primary-repair.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "primary-repair: accepted ledger observation indexes"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_reselected_activation_seed_parent(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/activation.json")
            case["comparisons"][0]["snapshot"]["storedNsmValueBalances"] = {
                "candidate": 20_001, "canopy-reference": 20_001,
            }
            self.write_json(root / "cases/activation.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "activation: stored predecessor and logical NU7 seed"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_capsule_rejects_reselected_reissuance_parent_accounting(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            self.selected_nu7_capsule(root)
            case = capsule._json(root / "cases/reissuance.json")
            parent = case["comparisons"][0]["snapshot"]
            parent["state"]["nsmValueBalance"] = 26_001
            parent["storedNsmValueBalances"] = {"candidate": 26_001, "canopy-reference": 26_001}
            for source in parent["snapshots"]:
                source["snapshot"]["identity"]["nsmValueBalance"] = 26_001
            self.write_json(root / "cases/reissuance.json", case)
            digest = self.seal_selected_nu7_capsule(root)
            with self.assertRaisesRegex(ValueError, "reissuance: actual compared accounting state"):
                capsule.verify_nu7(root, digest)

    def test_selected_nu7_manifest_digest_rejects_byte_tampering(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-nu7-capsule-") as directory:
            root = Path(directory)
            digest = self.selected_nu7_capsule(root)
            manifest = root / "manifest.json"
            manifest.write_bytes(manifest.read_bytes().replace(b"configured", b"counterfeit"))
            with self.assertRaisesRegex(ValueError, "NU7 capsule manifest SHA-256 differs from the selected digest"):
                capsule.verify_nu7(root, digest)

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
