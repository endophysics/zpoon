"""Check the continuous NU6.3 originals, bound native jobs, and compared ledger."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, replace
from functools import reduce
from hashlib import blake2b, sha256
from pathlib import Path

from historical_capture import SessionCapture, records
from historical_nu5_evidence import bound_raw, frames, lines, require
from historical_nu6_evidence import BALANCES, assert_bound_receipts, claim_value, compared
from observations import identity

ACTIVATION, CUTOFF = 420, 480
BRANCH = 0x37A5165B
PREFIX_INDEX_SHA256 = "f92eed3586dc37b443615d985f2a84f944d52479512e3098e6e223a77ed77ce5"
MAX_MONEY = 2_100_000_000_000_000
HISTORY_PERSONALIZATION = b"ZcashHistory" + BRANCH.to_bytes(4, "little")
# ZIP-224 empty depth-32 Sinsemilla root in history's little-endian order.
EMPTY_IRONWOOD_ROOT = bytes.fromhex("2fd8e51a03d9bbe2dd809831b1497aeb68a6e37ddf707ced4aa2d8dff13529ae")[::-1]
CAPABILITY_CONTROLS = {"nu7-actual-boundary", "nu7-false-claimed-height"}
SAPLING_SPEND_HEIGHT = 429
SAPLING_ANCHOR_CONTROL = "nu63-v6-sapling-known-anchor-proof-binding"
MIXED_PROOF_CONTROL = "nu63-mixed-ironwood-proof-invalid"
V5_RESTRICTIONS = {"v5-orchard-inflow": "orchard_restricted", "v5-orchard-coinbase": "coinbase"}
# Expected first candidate boundary, not a classification inferred from the
# fixture manifest or from the reference's prose diagnostic.
CONTROLS = {
    "nu63-ironwood-proof-invalid": (420, "ironwood_proof", "finalize", "native_invalid", 15),
    "nu63-ironwood-proof-short": (420, "ironwood_proof_length", "parse", "non_canonical_block", None),
    "nu63-ironwood-proof-long": (420, "ironwood_proof_length", "parse", "non_canonical_block", None),
    "nu63-ironwood-coinbase-recovery": (420, "ironwood_recovery", "finalize", "native_invalid", 17),
    "nu63-ironwood-coinbase-spends-enabled": (420, "coinbase_enable_spends_ironwood", "prepare", "coinbase", None),
    "nu63-old-history-root": (421, "history_reset", "finalize", "commitment", None),
    "nu63-fixed-circuit-v5-orchard": (422, "orchard_proof", "finalize", "native_invalid", 11),
    "nu63-v5-wrong-wire-branch": (422, "nu6_3_branch_id", "prepare", "transaction_version", None),
    "nu63-stale-history-carry": (422, "history_carry", "finalize", "commitment", None),
    "nu63-orchard-proof-invalid": (424, "orchard_proof", "finalize", "native_invalid", 11),
    MIXED_PROOF_CONTROL: (424, "ironwood_proof", "finalize", "native_invalid", 15),
    "nu63-orchard-proof-short": (424, "orchard_proof_length", "parse", "non_canonical_block", None),
    "nu63-orchard-proof-long": (424, "orchard_proof_length", "parse", "non_canonical_block", None),
    "nu63-mixed-ironwood-proof-short": (424, "ironwood_proof_length", "parse", "non_canonical_block", None),
    "nu63-mixed-ironwood-proof-long": (424, "ironwood_proof_length", "parse", "non_canonical_block", None),
    "nu63-orchard-cross-address-enabled": (424, "orchard_cross_address_flag", "parse", "non_canonical_block", None),
    "nu63-ironwood-reserved-flag": (424, "ironwood_reserved_flag", "parse", "non_canonical_block", None),
    "nu63-v6-invalid-version-group": (425, "nu63_version_group", "parse", "non_canonical_block", None),
    "nu63-v6-missing-ironwood-count": (425, "nu63_conditional_fields", "parse", "non_canonical_block", None),
    "nu63-ironwood-double-spend": (427, "duplicate_nullifier", "prepare", "duplicate_nullifier", None),
    SAPLING_ANCHOR_CONTROL: (SAPLING_SPEND_HEIGHT, "sapling_anchor_proof_binding", "finalize", "native_invalid", 6),
    "nu63-v6-wrong-wire-branch": (424, "nu6_3_branch_id", "parse", "non_canonical_block", None),
}


def _one(receipts: list[dict], kind: int, tx_index: int = 0) -> dict:
    work = [item for item in receipts if (item["job"]["kind"], item["job"]["txIndex"]) == (kind, tx_index)]
    require(len(work) == 1 and work[0]["ok"] is True and work[0]["code"] == "ok",
            f"expected exactly one successful job {kind} for tx {tx_index}")
    return work[0]


def _job_provenance(job: dict) -> dict:
    return {key: job[key] for key in ("height", "blockHash", "parentHash", "rawSha256", "profileSha256", "kind")}


def _component(work: Path, snapshot: dict, height: int, name: str, evidence: list[dict]) -> set[str]:
    binding = next(row["snapshot"] for row in snapshot["snapshots"] if row["source"] == "candidate")
    fields = {field["component"]: field["sha256"] for field in binding["componentSha256"]}
    path = work / "snapshots/primary" / f"{height:010d}-accepted" / "candidate" / f"{name}.jsonl"
    actual = identity(path)
    require(actual["sha256"] == fields[name], f"H{height}: retained {name} bytes differ from the comparison")
    evidence.append(actual)
    return set(lines(path))


def _transaction_fees(transactions: list[dict], receipts: list[dict]) -> list[int]:
    fees = []
    for tx_index, tx in enumerate(transactions[1:], 1):
        previous = _one(receipts, 1, tx_index)["job"]["previousOutputs"] if tx["inputs"] else []
        require(len(previous) == len(tx["inputs"]), f"tx {tx_index}: previous outputs are not fully bound")
        fee = sum(out["value"] for out in previous) - claim_value(tx)
        fee += (tx["ironwood"] or {}).get("valueBalance", 0)
        fee += sum(js["vpubNew"] - js["vpubOld"] for js in tx["joinSplits"])
        require(0 <= fee <= MAX_MONEY, f"tx {tx_index}: derived fee out of range")
        fees.append(fee)
    return fees


def _compact_size(value: int) -> bytes:
    if value < 253:
        return bytes((value,))
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes((tag,)) + value.to_bytes(width, "little")
    raise ValueError("History V3 CompactSize exceeds u64")


@dataclass(frozen=True)
class _HistoryNode:
    """ZIP-221 metadata plus ZIP-258 Ironwood fields, not a native cache entry."""

    commitment: bytes
    first_height: int
    last_height: int
    first_header: bytes
    last_header: bytes
    first_roots: tuple[bytes, ...]
    last_roots: tuple[bytes, ...]
    work: int
    tx_counts: tuple[int, ...]

    def preimage(self) -> bytes:
        time_and_target = b"".join(header[offset:offset + 4] for offset in (0, 4)
                                   for header in (self.first_header, self.last_header))
        sapling, orchard, ironwood = (left + right for left, right in zip(self.first_roots, self.last_roots))
        n_sapling, n_orchard, n_ironwood = map(_compact_size, self.tx_counts)
        return (self.commitment + time_and_target + sapling + self.work.to_bytes(32, "little")
                + _compact_size(self.first_height) + _compact_size(self.last_height) + n_sapling
                + orchard + n_orchard + ironwood + n_ironwood)

    def merge(self, right: _HistoryNode) -> _HistoryNode:
        return _HistoryNode(
            _history_digest(self.preimage() + right.preimage()), self.first_height, right.last_height,
            self.first_header, right.last_header, self.first_roots, right.last_roots, self.work + right.work,
            tuple(left + right for left, right in zip(self.tx_counts, right.tx_counts)),
        )


def _history_digest(preimage: bytes) -> bytes:
    return blake2b(preimage, digest_size=32, person=HISTORY_PERSONALIZATION).digest()


def _append_history_v3(peaks: list, leaf: _HistoryNode) -> tuple[list[dict], str]:
    index = peaks[-1][0] + 1 if peaks else 0
    size, kind, node = 1, b"\x01", leaf
    while peaks and peaks[-1][1] == size:
        left_index, _, _, left = peaks.pop()
        kind = b"\x00" + left_index.to_bytes(4, "little") + index.to_bytes(4, "little")
        index += 1
        size *= 2
        node = left.merge(node)
    peaks.append((index, size, kind, node))
    expected = [{"index": i, "entry": (kind + node.preimage()).ljust(326, b"\x00").hex()}
                for i, _, kind, node in peaks]
    root = reduce(_HistoryNode.merge, (node for _, _, _, node in peaks))
    return expected, _history_digest(root.preimage())[::-1].hex()


def _verify_history_v3(peaks: list, history: dict, state: dict, header: bytes, height: int,
                       tip: str, sapling_txs: int, orchard_txs: int, ironwood_txs: int,
                       ironwood_actions: int) -> dict | None:
    roots = tuple(bytes.fromhex(state[pool + "Root"])[::-1] for pool in ("sapling", "orchard", "ironwood"))
    bits = int.from_bytes(header[4:], "little")
    shift = 8 * ((bits >> 24) - 3)
    mantissa = bits & 0x7fffff
    target = mantissa << shift if shift >= 0 else mantissa >> -shift
    block_work = (1 << 256) // (target + 1)
    leaf = _HistoryNode(bytes.fromhex(tip)[::-1], height, height, header, header, roots, roots,
                        block_work, (sapling_txs, orchard_txs, ironwood_txs))
    fault = None
    if height == ACTIVATION:
        empty = (*roots[:2], EMPTY_IRONWOOD_ROOT)
        fault = ("empty-ironwood-root", replace(leaf, first_roots=empty, last_roots=empty))
    elif height == 428:
        fault = ("ironwood-action-count-as-transaction-count",
                 replace(leaf, tx_counts=(sapling_txs, orchard_txs, ironwood_actions)))
    wrong_peaks, wrong_root = _append_history_v3(peaks.copy(), fault[1]) if fault else (None, None)
    expected, root = _append_history_v3(peaks, leaf)
    require(history["peaks"] == expected and history["root"] == root,
            f"H{height}: History V3 differs from independent ZIP metadata, padded entries, or root")
    if fault:
        require(history["peaks"] != wrong_peaks and history["root"] != wrong_root,
                f"H{height}: native epoch does not distinguish {fault[0]}")
        return {"fault": fault[0], "observationLevel": "independent-metadata",
                "acceptedRoot": root, "counterfactualRoot": wrong_root}
    return None


def _require_controls(work: Path, controls: dict, blocks: dict, comparisons: dict, projections: dict,
                      receipts: dict, profile: str, evidence: list[dict]) -> None:
    missing = (CONTROLS.keys() | CAPABILITY_CONTROLS) - controls.keys()
    require(not missing, f"missing mandatory NU6.3 controls: {sorted(missing)}")
    for name in (*CONTROLS, *sorted(CAPABILITY_CONTROLS)):
        event = controls[name]
        control = event["control"]
        height, raw = event["height"], control["rawSha256"]
        parent = blocks[height - 1]["blockHash"]
        require(control["parentHeight"] == height - 1 and control["parentHash"] == parent,
                f"{name}: stale accepted parent")
        evidence.append(bound_raw(work, control))
        before, after = (compared(comparisons, height - 1, f"{name}-{suffix}", parent) for suffix in ("before", "after"))
        require(before["state"] == after["state"] and
                [(row["source"], row["snapshot"]["componentSha256"]) for row in before["snapshots"]] ==
                [(row["source"], row["snapshot"]["componentSha256"]) for row in after["snapshots"]],
                f"{name}: control mutated compared state")
        peers = event["references"]
        require(len(peers) == 1, f"{name}: missing continuous Zebra reference")
        reference = peers[0]
        decision = event["candidate"]["response"]
        jobs = receipts.get(raw, [])
        projection = projections.get(raw)
        if projection is not None:
            require(projection["rawSha256"] == raw and projection["parentHash"] == parent,
                    f"{name}: projection not bound to original and parent")
            assert_bound_receipts(event, projection, jobs, profile)
        else:
            require(not jobs, f"{name}: parser rejection emitted jobs")
        if name in CAPABILITY_CONTROLS:
            require(height == CUTOFF and event["actualParentDerivedHeight"] and not event["consensusNegativeEvidence"]
                    and projection is not None and not jobs and event["candidateJobsDispatched"] == 0
                    and (event["coinbaseClaimedHeight"] == CUTOFF if name == "nu7-actual-boundary"
                         else event["coinbaseClaimedHeight"] < CUTOFF)
                    and all(side["outcome"] == "unsupported" and side["stage"] == "capability"
                            and side["reasonCode"] == "nu7" and "jobs" not in side for side in (decision, reference)),
                    f"{name}: not an actual no-dispatch capability refusal")
            continue
        expected_height, target, stage, reason, native = CONTROLS[name]
        require((height, control["target"], decision["stage"], decision["reasonCode"],
                 event["candidate"]["failedNativeKind"]) == (expected_height, target, stage, reason, native)
                and decision["outcome"] == reference["outcome"] == "rejected"
                and reference["stage"] == control["sourceStage"] == "commit"
                and reference["reasonCode"] == control["sourceCode"] == "zebra_rejected"
                and reference["reason"] == control["sourceDetail"]
                and blocks[height]["candidate"]["outcome"] == "accepted"
                and after["_archiveOrder"] < blocks[height]["_archiveOrder"], f"{name}: wrong control boundary or repair")
        if native is not None:
            require(jobs and jobs[-1]["job"]["kind"] == native and jobs[-1]["ok"] is False
                    and all(job["ok"] for job in jobs[:-1]), f"{name}: missed the targeted native job")
        if name in (SAPLING_ANCHOR_CONTROL, MIXED_PROOF_CONTROL):
            expected = "sapling" if name == SAPLING_ANCHOR_CONTROL else "ironwood"
            require(projection is not None and event["primitiveBoundary"] == {"blockHash": projection["hash"], "receipts": jobs}
                    and jobs[-1]["job"]["txIndex"] == 1 and jobs[-1]["code"] == expected,
                    f"{name}: exact first native failure was not captured")
            if name == MIXED_PROOF_CONTROL:
                healthy = projections[blocks[height]["rawSha256"]]["transactions"][1]
                altered = projection["transactions"][1]
                require(healthy == {**altered, "authDigest": healthy["authDigest"]}
                        and healthy["authDigest"] != altered["authDigest"]
                        and altered["ironwood"]["proofLength"] == 2720 + 2272,
                        f"{name}: expected only authorization to change and retain canonical Ironwood length")
                orchard = _one(jobs[:-1], 11, 1)
                require((orchard["proofs"], orchard["spendSignatures"], orchard["bindingSignatures"]) == (1, 2, 1),
                        f"{name}: earlier Orchard authorization was not verified")
        if target.endswith("_proof_length"):
            label = "ironwood" if target.startswith("ironwood") else "orchard"
            diagnostic = event[label + "ProofLengthDiagnostics"]["nativeParseDiagnostic"]
            count = 2 if height == 424 and label == "orchard" else 1
            require(diagnostic["actionCount"] == count and
                    diagnostic["actualProofLength"] == diagnostic["expectedProofLength"] + (-1 if name.endswith("-short") else 1),
                    f"{name}: failure does not identify its serialized bundle's actual proof size")


def _require_sapling_spend(originals: dict, controls: dict, projections: dict, states: dict) -> dict:
    height = SAPLING_SPEND_HEIGHT
    transactions, receipts = originals.get(height, ([], []))
    require(len(transactions) == 2, "missing genuine H429 V6 Sapling spend")
    tx = transactions[1]
    require(tx["version"] == 6 and tx["consensusBranchId"] == BRANCH
            and len(tx["saplingSpends"]) == 1 and len(tx["saplingCommitments"]) == 2
            and tx["orchard"] is None and tx["ironwood"] is None,
            "missing genuine H429 V6 Sapling spend")
    job = _one(receipts, 6, 1)
    require((job["proofs"], job["spendSignatures"], job["bindingSignatures"]) == (3, 1, 1)
            and job["job"]["previousOutputs"] == (_one(receipts, 1, 1)["job"]["previousOutputs"] if tx["inputs"] else [])
            and len(job["job"]["previousOutputs"]) == len(tx["inputs"]),
            "H429: Sapling work omits real proof, signatures, or previous outputs")
    original_anchor = states[height - 1]["saplingRoot"]
    earlier_anchor = states[425]["saplingRoot"]
    require(tx["saplingSpends"][0]["anchor"] == original_anchor and original_anchor != earlier_anchor
            and states[426]["saplingRoot"] == original_anchor,
            "H429: missing two distinct anchors from the accepted Sapling ancestry")
    require(SAPLING_ANCHOR_CONTROL in controls, f"missing required {SAPLING_ANCHOR_CONTROL}")
    negative = projections[controls[SAPLING_ANCHOR_CONTROL]["control"]["rawSha256"]]["transactions"][1]
    spend = negative["saplingSpends"]
    require(len(spend) == 1 and spend[0]["anchor"] == earlier_anchor
            and {**negative, "saplingSpends": [{**spend[0], "anchor": original_anchor}], "authDigest": tx["authDigest"]} == tx
            and negative["authDigest"] != tx["authDigest"],
            "H429: alternate known-anchor negative changed the TXID/effects or did not change authorization")
    return {"success": job, "txid": tx["hash"], "originalAnchor": original_anchor, "alternateAnchor": earlier_anchor,
            "control": SAPLING_ANCHOR_CONTROL, "firstFailedKind": 6}


def require_v5_restrictions(binding: dict | None, blocks: dict, comparisons: dict, rows: dict, profile: str) -> None:
    require(isinstance(binding, dict), "missing mandatory V5 supplied-projection worker probes")
    checks = {row["name"]: row for row in binding["controls"]}
    require(len(checks) == len(binding["controls"]) and checks.keys() == V5_RESTRICTIONS.keys(),
            f"V5 supplied-projection worker probe inventory differs; missing={sorted(V5_RESTRICTIONS.keys() - checks.keys())}")
    prior = compared(comparisons, 421, "accepted", rows[421]["blockHash"])
    before = next(row["snapshot"] for row in prior["snapshots"] if row["source"] == "candidate")
    require(binding["lane"] == "receipt-controls-nu62" and binding["scope"] == "supplied-projection"
            and binding["original"] == rows[422] and binding["profileSha256"] == profile
            and binding["before"] == before and binding["consensusNegativeEvidence"] is False
            and binding["repairResponse"] == blocks[422]["candidate"]["response"],
            "V5 worker probes are not bound to the original H421 parent and its healthy H422 repair")
    for name, reason in V5_RESTRICTIONS.items():
        require(checks[name]["after"] == before and checks[name]["response"] ==
                {"schemaVersion": 2, "outcome": "rejected", "stage": "prepare", "reasonCode": reason},
                f"{name}: wrong worker preparation failure or accepted state changed")


def _verify_v5_worker_exchange(work: Path, binding: dict, original: dict) -> list[dict]:
    capture = SessionCapture.at(work, "receipt-controls-nu62-lean")
    sequences = capture.select_requests(lambda row: row.get("command") == "prepare"
                                        and row["block"]["rawSha256"] == original["rawSha256"])
    require(len(sequences) == 3, "V5 worker capture lacks both probes and healthy preparation")
    inflow, coinbase = deepcopy(original), deepcopy(original)
    inflow["transactions"][1]["orchard"]["valueBalance"] = -1
    ordinary = original["transactions"][1]
    coinbase["transactions"][0].update({field: ordinary[field] for field in
                                        ("version", "versionGroupId", "consensusBranchId", "overwintered", "authDigest")})
    coinbase["transactions"][0]["orchard"] = {
        **ordinary["orchard"], "enableSpends": False, "enableOutputs": True, "valueBalance": 0,
    }
    for name, projection, sequence in zip(V5_RESTRICTIONS, (inflow, coinbase), sequences[:2], strict=True):
        sent, received, _ = capture.exchange(sequence)
        [request], [response] = records(sent), records(received)
        require(request["block"] == projection and response ==
                next(row["response"] for row in binding["controls"] if row["name"] == name),
                f"{name}: capture did not carry exactly the supplied projection and preparation rejection")
    sent, received, _ = capture.exchange(sequences[2])
    finalize, accepted, _ = capture.exchange(sequences[2] + 2)
    require(records(sent)[0]["block"] == original and records(received)[0]["outcome"] == "prepared"
            and records(finalize)[0]["command"] == "finalize" and records(accepted) == [binding["repairResponse"]],
            "V5 worker capture lacks actual healthy repair")
    return [identity(path) for path in (*capture.paths.values(), work / "frames/receipt-controls-nu62-lean.jsonl")]


def qualify_nu63_ledger(work: Path, blocks: dict, comparisons: dict, controls: dict,
                        policy: dict, profile: str, pool_binding: dict | None,
                        activation_binding: dict | None, v5_binding: dict | None) -> tuple[dict, dict, list[dict], dict]:
    index = work / "inputs/corpus/prefix.index.jsonl"
    with index.open("rb") as stream:
        prefix = sha256()
        for _ in range(ACTIVATION):
            prefix.update(stream.readline())
    require(prefix.hexdigest() == PREFIX_INDEX_SHA256, "NU6.3 changed the checked H0–419 index")
    log = work / "logs/primary-modern-primitives.stdout.raw"
    projections, receipts = frames(log)
    evidence = [identity(index), identity(log)]
    rows = {row["height"]: row for row in lines(index)}
    states, report, originals = {}, {}, {}
    history_peaks = []
    for height in range(ACTIVATION - 1, CUTOFF):
        event = blocks[height]
        raw, tip = event["rawSha256"], event["blockHash"]
        projection, jobs = projections[raw], receipts[raw]
        require(rows[height]["rawSha256"] == raw and rows[height]["blockHash"] == tip
                and projection["hash"] == tip and projection["parentHash"] == blocks[height - 1]["blockHash"]
                and event["canopyFullCommitPresent"] and len(event["references"]) == 1
                and all(job["ok"] for job in jobs), f"H{height}: original lacks bound native execution and Zebra commit")
        assert_bound_receipts(event, projection, jobs, profile)
        observation = event["acceptedLedgerObservation"]
        require(observation["rawBoundProjection"] == projection and observation["primitiveReceipts"] == jobs
                and observation["nativeSuppliedMonetaryState"] is False, f"H{height}: ledger did not interpret original jobs")
        retained_raw = bound_raw(work, rows[height])
        evidence.append(retained_raw)
        snapshot = compared(comparisons, height, "accepted", tip)
        state = states[height] = snapshot["state"]
        originals[height] = projection["transactions"], jobs
        require(state.get("nsmValueBalance") == 0
                and snapshot.get("storedNsmValueBalances") == {"candidate": 0, "canopy-reference": 0},
                f"H{height}: the legacy NU6.3 lane exposes an active or unbound NSM reserve")
        if height < ACTIVATION:
            require(state["inactiveComponents"] == ["ironwood"] and state["orchardLeafCount"] > 0,
                    "pre-activation state did not retain Orchard separately from inactive Ironwood")
            continue
        before = states[height - 1]
        fees = _transaction_fees(projection["transactions"], jobs)
        groups = {}
        for pool, kind, append in (("orchard", 11, 12), ("ironwood", 15, 16)):
            selected = [(i, tx[pool]) for i, tx in enumerate(projection["transactions"]) if tx.get(pool)]
            groups[pool] = selected
            coordinate = pool + "ValueBalance"
            delta = -sum(bundle["valueBalance"] for _, bundle in selected)
            require(state[coordinate] == before.get(coordinate, 0) + delta,
                    f"H{height}: {pool} delta does not match its own serialized balance")
            key = pool + "LeafCount"
            new_count = sum(len(bundle["actions"]) for _, bundle in selected)
            require(state[key] == before.get(key, 0) + new_count, f"H{height}: wrong {pool} action count")
            require([item["job"]["txIndex"] for item in jobs if item["job"]["kind"] == kind] == [i for i, _ in selected],
                    f"H{height}: native proof work does not match exact {pool} presence")
            for i, bundle in selected:
                require(bundle["proofLength"] == 2720 + 2272 * len(bundle["actions"])
                        and _one(jobs, kind, i)["proofs"] == 1, f"H{height}: {pool} proof/count mismatch")
                tx = projection["transactions"][i]
                require(tx["consensusBranchId"] == BRANCH and (tx["version"] == 6 if pool == "ironwood" else
                        i != 0 and tx["version"] in (5, 6) and bundle["valueBalance"] >= 0 and not bundle["enableCrossAddress"]),
                        f"H{height}: invalid {pool} version, branch, or restriction")
            receipt = _one(jobs, append)
            require(receipt[pool + "Root"] == state[pool + "Root"] and
                    receipt[pool + "Frontier"] == state[pool + "Frontier"], f"H{height}: wrong {pool} installation")
            if not new_count:
                require(state[pool + "Root"] == before[pool + "Root"] and
                        state[pool + "Frontier"] == before[pool + "Frontier"], f"H{height}: changed absent {pool}")
        coordinates = (*BALANCES, "ironwoodValueBalance")
        require(state["inactiveComponents"] == [] and all(0 <= state[key] <= MAX_MONEY for key in coordinates),
                f"H{height}: incomplete six-coordinate state")
        total = sum(state[key] for key in coordinates)
        subsidy = total - sum(before.get(key, 0) for key in coordinates)
        deferred = state["deferredValueBalance"] - before["deferredValueBalance"]
        coinbase = projection["transactions"][0]
        claim = claim_value(coinbase) - (coinbase.get("ironwood") or {}).get("valueBalance", 0)
        require(total <= MAX_MONEY and claim + deferred == subsidy + sum(fees), f"H{height}: inexact coinbase or ledger delta")
        if height in policy:
            require(subsidy == policy[height]["subsidy"] and deferred == policy[height]["deferredNetChange"],
                    f"H{height}: ledger contradicts height-derived compiled policy")
        auth, append = _one(jobs, 13), _one(jobs, 9)
        history = append["history"]
        leaves = height - ACTIVATION + 1
        require(auth["job"]["history"]["root"] == before["history"]["root"] and auth["blockCommitment"] == projection["commitment"]
                and (append["job"]["history"] is None if leaves == 1 else
                     append["job"]["history"]["root"] == before["history"]["root"])
                and history["branchId"] == BRANCH and history["leafCount"] == leaves
                and history["nodeCount"] == 2 * leaves - leaves.bit_count()
                and {key: value for key, value in history.items() if key != "peaks"} == state["history"]
                and len(history["peaks"]) == leaves.bit_count()
                and all(len(bytes.fromhex(peak["entry"])) == 326 for peak in history["peaks"]),
                f"H{height}: V3 metadata or pre-reset commitment mismatch")
        with Path(retained_raw["path"]).open("rb") as stream:
            stream.seek(100)  # The raw header's time and nBits follow three 32-byte hashes.
            time_and_target = stream.read(8)
        counterfactual = _verify_history_v3(
            history_peaks, history, state, time_and_target, height, tip,
            sum(bool(tx["saplingSpends"] or tx["saplingCommitments"]) for tx in projection["transactions"]),
            len(groups["orchard"]), len(groups["ironwood"]), sum(len(bundle["actions"]) for _, bundle in groups["ironwood"]),
        )
        report[height] = {"rawSha256": raw, "blockHash": tip, "fees": fees, "coinbase": claim, "subsidy": subsidy,
                          "poolDeltas": {key: state[key] - before.get(key, 0) for key in coordinates},
                          "ironwoodTransactions": len(groups["ironwood"]), "history": state["history"]}
        if counterfactual:
            report[height]["historyCounterfactual"] = counterfactual

    coinbase, activation_jobs = originals[420]
    recovered = _one(activation_jobs, 17)["recoveredOutputs"]
    require(len(coinbase) == 1 and coinbase[0]["version"] == 6 and not coinbase[0]["ironwood"]["enableSpends"]
            and recovered and all(item["plaintextVersion"] == 3 for item in recovered)
            and sum(item["value"] for item in recovered) == states[420]["ironwoodValueBalance"],
            "H420: Ironwood coinbase lacks bound consensus recovery")
    entry = _one(activation_jobs, 9)["history"]["peaks"][0]["entry"]
    commitment = _one(activation_jobs, 13)["blockCommitment"]
    expected_receipt_poisons = [
        ("nu63_wrong_recovery_version", 17, "/recoveredOutputs/0/plaintextVersion", 3, 2, "coinbase"),
        ("nu63_wrong_v3_node_count", 9, "/history/nodeCount", 1, 2, "history"),
        ("nu63_wrong_v3_entry_width", 9, "/history/peaks/0/entry", entry, entry[:2 * 253], "history"),
        ("nu63_wrong_auth_commitment", 13, "/blockCommitment", commitment,
         "1" * 64 if commitment == "0" * 64 else "0" * 64, "commitment"),
    ]
    require(isinstance(activation_binding, dict)
            and activation_binding["acceptedStateUnchangedDuringPoisons"] is True
            and activation_binding["consensusNegativeEvidence"] is False
            and activation_binding["repairResponse"] == blocks[420]["candidate"]["response"]
            and activation_binding["controls"] == [
                {"name": name, "job": _job_provenance(_one(activation_jobs, kind)["job"]),
                 "field": field, "before": before, "supplied": supplied,
                 "response": {"schemaVersion": 2, "outcome": "rejected", "stage": "finalize", "reasonCode": reason}}
                for name, kind, field, before, supplied, reason in expected_receipt_poisons],
            "activation receipt controls missed the exact recovery, history format, or authorization rejection")
    for height in (421, 426):
        tx = originals[height][0][1]
        require(tx["version"] == 6 and tx["ironwood"]["enableSpends"] and tx["ironwood"]["enableCrossAddress"]
                and tx["ironwood"]["anchor"] == states[height - 1]["ironwoodRoot"], f"H{height}: missing retained Ironwood spend")
    v5 = originals[422][0][1]
    require(v5["version"] == 5 and v5["orchard"]["enableSpends"] and v5["ironwood"] is None
            and any(tx["version"] == 4 for tx in originals[423][0]), "historical V4/V5 continuation missing")
    transfer = originals[424][0][1]
    require(transfer["version"] == 6 and len(transfer["orchard"]["actions"]) == 2 and len(transfer["ironwood"]["actions"]) == 1
            and report[424]["poolDeltas"]["orchardValueBalance"] < 0 < report[424]["poolDeltas"]["ironwoodValueBalance"]
            and report[424]["fees"] == [10_000], "H424: unequal-count Orchard-to-Ironwood transfer missing")
    sapling_tx = originals[425][0][1]
    require(sapling_tx["version"] == 6 and len(sapling_tx["saplingCommitments"]) == 2 and not sapling_tx["saplingSpends"]
            and not sapling_tx["orchard"] and not sapling_tx["ironwood"]
            and _one(originals[425][1], 6, 1)["proofs"] == 2,
            "H425: genuine output-only V6 Sapling authorization is missing")
    require(_one(originals[425][1], 6, 1)["job"]["previousOutputs"] == [v5["outputs"][0]],
            "H425: output-only Sapling authorization lost the actual H422 transparent previous output")
    ancestor = originals[426][0][2]
    require(ancestor["version"] == 6 and not ancestor["saplingSpends"] and len(ancestor["saplingCommitments"]) == 2
            and _one(originals[426][1], 6, 2)["job"]["previousOutputs"] == [sapling_tx["outputs"][0]],
            "H426: ancestry extension lost its actual H425 output or Sapling commitments")
    report[SAPLING_SPEND_HEIGHT]["saplingSpend"] = _require_sapling_spend(originals, controls, projections, states)
    require_v5_restrictions(v5_binding, blocks, comparisons, rows, profile)
    evidence.extend(_verify_v5_worker_exchange(work, v5_binding, projections[blocks[422]["rawSha256"]]))
    require(report[427]["ironwoodTransactions"] == 0 and report[428]["ironwoodTransactions"] == 2
            and sum(len(tx["ironwood"]["actions"]) for tx in originals[428][0] if tx["ironwood"]) == 3,
            "missing Ironwood absence and a V3 transaction count distinct from the action count")
    parent, child = (compared(comparisons, height, "accepted", blocks[height]["blockHash"]) for height in (423, 424))
    for pool in ("orchard", "ironwood"):
        before = _component(work, parent, 423, pool + "Nullifiers", evidence)
        after = _component(work, child, 424, pool + "Nullifiers", evidence)
        added = {action["nullifier"] for action in transfer[pool]["actions"]}
        require(not before & added and after == before | added, f"H424: wrong {pool} nullifier namespace")
    require(isinstance(pool_binding, dict) and pool_binding["name"] == "nu63_action_proof_receipt_binding"
            and pool_binding["actualOriginalReceipts"] is True and pool_binding["acceptedStateUnchangedDuringPoison"] is True
            and pool_binding["consensusNegativeEvidence"] is False and pool_binding["txIndex"] == 1,
            "missing actual mixed-pool receipt and frontier controls")
    jobs = [_one(originals[424][1], kind, 1)["job"] for kind in (11, 15)]
    require(pool_binding["jobs"] == [_job_provenance(job) for job in jobs]
            and all(pool_binding[key] == {"schemaVersion": 2, "outcome": "operational", "reason": "receipt coverage failed"}
                    for key in ("proofSwap", "frontierSwap"))
            and pool_binding["repairResponse"]["outcome"] == "accepted"
            and pool_binding["repairResponse"]["height"] == 424
            and pool_binding["repairResponse"]["blockHash"] == blocks[424]["blockHash"],
            "mixed-pool receipt controls lost their raw, context, failed stage, or repair binding")
    _require_controls(work, controls, blocks, comparisons, projections, receipts, profile, evidence)
    omissions = {}

    def reject(name, diagnostic, check, *args):
        try:
            check(*args)
        except ValueError as error:
            require(diagnostic in str(error), f"{name}: rejected at an unrelated evidence gate: {error}")
            omissions[name] = str(error)
        else:
            raise ValueError(f"{name}: incomplete review evidence received credit")

    reject("substitute-output-only-for-v6-sapling-spend", "missing genuine H429 V6 Sapling spend",
           _require_sapling_spend, originals | {SAPLING_SPEND_HEIGHT: originals[425]}, controls, projections, states)
    for name in (SAPLING_ANCHOR_CONTROL, MIXED_PROOF_CONTROL):
        reject(f"omit-{name}", name, _require_controls, work, {key: value for key, value in controls.items() if key != name},
               blocks, comparisons, projections, receipts, profile, [])
    for name in V5_RESTRICTIONS:
        reject(f"omit-{name}", name, require_v5_restrictions,
               {**v5_binding, "controls": [row for row in v5_binding["controls"] if row["name"] != name]},
               blocks, comparisons, rows, profile)
    return {
        "nu63-profile-and-prefix-provenance": 1,
        "nu63-v6-format-and-conditional-fields": 7,
        "nu63-postnu63-circuit-primary-input": 3,
        "nu63-ironwood-state-anchor-nullifier": 3,
        "nu63-ironwood-receipt-and-frontier-binding": 2,
        "nu63-ironwood-proof-length-and-recovery": 5,
        "nu63-six-coordinate-accounting": len(report),
        "nu63-coinbase-shape-and-recovery": 4,
        "nu63-history-v3-transition": len(report),
        "nu63-v6-sapling-spend-anchor-binding": 2,
        "nu63-mixed-ironwood-proof-binding": 1,
        "nu63-v5-supplied-projection-restrictions": len(V5_RESTRICTIONS),
        "nu63-genesis-continuous-replay": CUTOFF,
        "nu63-independent-primitive-oracle": len(report),
        "nu63-adversarial-rejection-continuation": len(CONTROLS),
        "nu63-nu7-capability": len(CAPABILITY_CONTROLS),
    }, report, evidence, omissions
