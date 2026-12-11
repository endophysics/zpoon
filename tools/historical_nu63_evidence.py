"""Independent ZIP 221 history construction and continuous NU6.3 evidence."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, replace
from hashlib import blake2b, sha256
from pathlib import Path

from historical_capture import SessionCapture, read_hash_map, records
from historical_nu5_evidence import bound_raw, frames, lines, require
from historical_nu6_evidence import BALANCES, assert_bound_receipts, claim_value, compared
from mixed_block_reference import _authorization_tree, _parse_old
from observations import identity
from v5_cases import parse_v5
from v6_reference import _feasible, _header, _read_compact, parse_v6

ACTIVATION, CUTOFF = 420, 480
BRANCH = 0x37A5165B
PREFIX_INDEX_SHA256 = "f92eed3586dc37b443615d985f2a84f944d52479512e3098e6e223a77ed77ce5"
MAX_MONEY = 2_100_000_000_000_000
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


def _component(work: Path, snapshot: dict, height: int, name: str, evidence: list[dict]) -> dict[str, str]:
    binding = next(row["snapshot"] for row in snapshot["snapshots"] if row["source"] == "candidate")
    fields = {field["component"]: field["sha256"] for field in binding["componentSha256"]}
    path = work / "snapshots/primary" / f"{height:010d}-accepted" / "candidate" / f"{name}.jsonl"
    actual = identity(path)
    require(actual["sha256"] == fields[name], f"H{height}: retained {name} bytes differ from the comparison")
    evidence.append(actual)
    return read_hash_map(lines(path), f"H{height}: {name}")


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


U256 = 1 << 256
U64 = 1 << 64
MAX_CACHE_NODES = (1 << 32) - 1


def _compact_size(value: int) -> bytes:
    if 0 <= value < 253:
        return bytes((value,))
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if 253 <= value < 1 << (8 * width):
            return bytes((tag,)) + value.to_bytes(width, "little")
    raise ValueError("history CompactSize is outside u64")


@dataclass(frozen=True)
class HistoryEpoch:
    format: int
    branch: int

    def __post_init__(self):
        if self.format not in (1, 2, 3) or not 0 <= self.branch < 1 << 32:
            raise ValueError("invalid history epoch")

    @property
    def entry_width(self) -> int:
        return 180 + 73 * (self.format - 1)

    def digest(self, message: bytes) -> bytes:
        return blake2b(message, digest_size=32,
                       person=b"ZcashHistory" + self.branch.to_bytes(4, "little")).digest()


@dataclass(frozen=True)
class HistoryNode:
    """Canonical protocol metadata, with hashes in internal byte order."""

    commitment: bytes
    first_height: int
    last_height: int
    first_header: bytes  # Raw time and nBits, in that order.
    last_header: bytes
    first_roots: tuple[bytes, ...]
    last_roots: tuple[bytes, ...]
    work: int
    tx_counts: tuple[int, ...]

    def _check(self, epoch: HistoryEpoch) -> None:
        if (len(self.commitment) != 32 or len(self.first_header) != 8 or len(self.last_header) != 8
                or not (len(self.first_roots) == len(self.last_roots) == len(self.tx_counts) == epoch.format)
                or any(len(root) != 32 for root in (*self.first_roots, *self.last_roots))
                or not 0 <= self.work < U256):
            raise ValueError("invalid history node fields for format")
        if any(not 0 <= value < U64 for value in (self.first_height, self.last_height, *self.tx_counts)):
            raise ValueError("history CompactSize is outside u64")

    def preimage(self, epoch: HistoryEpoch) -> bytes:
        self._check(epoch)
        time_and_target = b"".join(header[offset:offset + 4] for offset in (0, 4)
                                   for header in (self.first_header, self.last_header))
        pools = tuple(left + right for left, right in zip(self.first_roots, self.last_roots))
        counts = tuple(map(_compact_size, self.tx_counts))
        return (self.commitment + time_and_target + pools[0] + self.work.to_bytes(32, "little")
                + _compact_size(self.first_height) + _compact_size(self.last_height) + counts[0]
                + b"".join(roots + count for roots, count in zip(pools[1:], counts[1:])))

    def merge(self, epoch: HistoryEpoch, right: HistoryNode) -> HistoryNode:
        counts = tuple(left + right for left, right in zip(self.tx_counts, right.tx_counts))
        if any(count >= U64 for count in counts):
            raise ValueError("history CompactSize is outside u64")
        return HistoryNode(
            epoch.digest(self.preimage(epoch) + right.preimage(epoch)), self.first_height, right.last_height,
            self.first_header, right.last_header, self.first_roots, right.last_roots, (self.work + right.work) % U256,
            counts,
        )


@dataclass(frozen=True)
class PeakRange:
    start: int  # Epoch-relative leaf ordinal.
    leaves: int
    position: int  # Zero-based persistent postorder index.


def persistent_nodes(leaves: int) -> int:
    if leaves < 0:
        raise ValueError("negative history length")
    return 2 * leaves - leaves.bit_count()


def peak_layout(leaves: int) -> tuple[PeakRange, ...]:
    """Independent layout by descending perfect-subtree sizes, not by carry."""
    if leaves < 0:
        raise ValueError("negative history length")
    start = end = 0
    peaks = []
    while leaves:
        size = 1 << (leaves.bit_length() - 1)
        end += 2 * size - 1
        peaks.append(PeakRange(start, size, end - 1))
        leaves -= size
        start += size
    return tuple(peaks)


def cache_capacity(leaves: int) -> bool:
    return persistent_nodes(leaves) <= MAX_CACHE_NODES


@dataclass(frozen=True)
class HistoryPeak:
    span: PeakRange
    node: HistoryNode

    def entry(self, epoch: HistoryEpoch) -> bytes:
        position = self.span.position
        tag = (b"\x01" if self.span.leaves == 1 else b"\x00"
               + (position - self.span.leaves).to_bytes(4, "little") + (position - 1).to_bytes(4, "little"))
        return (tag + self.node.preimage(epoch)).ljust(epoch.entry_width, b"\x00")


@dataclass(frozen=True)
class HistoryFrontier:
    epoch: HistoryEpoch
    leaf_count: int = 0
    peaks: tuple[HistoryPeak, ...] = ()

    def append(self, leaf: HistoryNode) -> HistoryFrontier:
        if not cache_capacity(self.leaf_count + 1):
            raise ValueError("history append exceeds cache capacity")
        leaf._check(self.epoch)
        if (leaf.first_height != leaf.last_height or leaf.first_header != leaf.last_header
                or leaf.first_roots != leaf.last_roots
                or (self.peaks and leaf.first_height != self.peaks[-1].node.last_height + 1)):
            raise ValueError("history append needs the next leaf")
        index, start, size, node = persistent_nodes(self.leaf_count), self.leaf_count, 1, leaf
        keep = len(self.peaks)
        while keep and self.peaks[keep - 1].span.leaves == size:
            older = self.peaks[keep - 1]
            start = older.span.start
            node = older.node.merge(self.epoch, node)
            index += 1
            size *= 2
            keep -= 1
        return HistoryFrontier(self.epoch, self.leaf_count + 1,
                               (*self.peaks[:keep], HistoryPeak(PeakRange(start, size, index), node)))

    def root_node(self) -> HistoryNode:
        if not self.peaks:
            raise ValueError("empty history has no root")
        root = self.peaks[0].node
        for peak in self.peaks[1:]:
            root = root.merge(self.epoch, peak.node)
        return root

    def cache(self) -> dict:
        return {
            "branchId": self.epoch.branch, "leafCount": self.leaf_count,
            "nodeCount": persistent_nodes(self.leaf_count),
            "root": self.epoch.digest(self.root_node().preimage(self.epoch))[::-1].hex(),
            "peaks": [{"index": peak.span.position, "entry": peak.entry(self.epoch).hex()} for peak in self.peaks],
        }


@dataclass(frozen=True)
class HistorySource:
    block_hash: bytes
    time_and_target: bytes
    tx_counts: tuple[int, int, int]
    action_counts: tuple[int, int]  # Orchard, Ironwood; for separating controls.

    def leaf(self, height: int, roots: tuple[bytes, ...], epoch: HistoryEpoch) -> HistoryNode:
        if any(self.tx_counts[epoch.format:]):
            raise ValueError("history source contains a pool absent from its format")
        bits = int.from_bytes(self.time_and_target[4:], "little")
        shift = 8 * ((bits >> 24) - 3)
        mantissa = bits & 0x7fffff
        target = mantissa << shift if shift >= 0 else mantissa >> -shift
        if bits & 0x800000 or not 0 < target < U256:
            raise ValueError("invalid history source target")
        node = HistoryNode(self.block_hash, height, height, self.time_and_target, self.time_and_target,
                           roots, roots, U256 // (target + 1), self.tx_counts[:epoch.format])
        node._check(epoch)
        return node


def history_source(raw: bytes) -> HistorySource:
    """Read original header hash/words and count serialized transaction occurrences.

    Reuse the independent V1–V4, V5 and V6 source readers, not native
    projections. This is structural inspection, not block admission.
    """
    _, header_end = _header(raw, 0, len(raw))
    count, at = _read_compact(raw, header_end, len(raw))
    _feasible(count["value"], len(raw) - at, 10)
    sapling = orchard = ironwood = orchard_actions = ironwood_actions = 0
    for _ in range(count["value"]):
        word = raw[at:at + 4]
        if word == b"\x06\x00\x00\x80":
            tx = parse_v6(raw, at, len(raw))
            at = tx["stop"]
            s = bool(tx["sapling"]["spends"] or tx["sapling"]["outputs"])
            o, i = len(tx["orchard"]["actions"]), len(tx["ironwood"]["actions"])
        elif word == b"\x05\x00\x00\x80":
            tx = parse_v5(raw, at, len(raw))
            at = tx["stop"]
            # The bounded view carries the same parsed transaction as the
            # V5 digest reference; use its serialized bundle occurrences.
            s = bool(tx["sapling"]["spends"] or tx["sapling"]["outputs"])
            o, i = len(tx["orchard"]["actions"]), 0
        else:
            _, at, tx, _ = _parse_old(raw, at, len(raw))
            s = bool(tx["saplingSpends"] or tx["saplingCommitments"])
            o = i = 0
        sapling += s
        orchard += bool(o)
        ironwood += bool(i)
        orchard_actions += o
        ironwood_actions += i
    if at != len(raw):
        raise ValueError("trailing bytes after history source block")
    block_hash = sha256(sha256(raw[:header_end]).digest()).digest()
    return HistorySource(block_hash, raw[100:108], (sapling, orchard, ironwood), (orchard_actions, ironwood_actions))


def history_leaf(raw: bytes, height: int, roots: tuple[bytes, ...], epoch: HistoryEpoch) -> HistoryNode:
    """Bind the leaf to original bytes and externally supplied post-block pool roots."""
    return history_source(raw).leaf(height, roots, epoch)


def _verify_history_v3(frontier: HistoryFrontier, history: dict, state: dict,
                       source: HistorySource, height: int, tip: str) -> tuple[HistoryFrontier, dict | None]:
    require(source.block_hash[::-1].hex() == tip, f"H{height}: original header hash differs from admitted tip")
    roots = tuple(bytes.fromhex(state[pool + "Root"])[::-1] for pool in ("sapling", "orchard", "ironwood"))
    leaf = source.leaf(height, roots, frontier.epoch)
    fault = None
    if height == ACTIVATION:
        empty = (*roots[:2], EMPTY_IRONWOOD_ROOT)
        fault = ("empty-ironwood-root", replace(leaf, first_roots=empty, last_roots=empty))
    elif height == 428:
        fault = ("ironwood-action-count-as-transaction-count",
                 replace(leaf, tx_counts=(*leaf.tx_counts[:2], source.action_counts[1])))
    after = frontier.append(leaf)
    expected = after.cache()
    require(history == expected, f"H{height}: History V3 differs from independent ZIP metadata, padded entries, or root")
    if fault:
        wrong = frontier.append(fault[1]).cache()
        require(expected["peaks"] != wrong["peaks"] and expected["root"] != wrong["root"],
                f"H{height}: native epoch does not distinguish {fault[0]}")
        return after, {"fault": fault[0], "observationLevel": "independent-metadata",
                       "acceptedRoot": expected["root"], "counterfactualRoot": wrong["root"]}
    return after, None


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


def _accepted_outcome(response: dict) -> dict:
    # Attempt ordinal and transcript are local to one worker. This older
    # ledger compares the accepted outcome across separate replay lanes.
    return {key: value for key, value in response.items() if key != "historyStage"}


def _check_old_history_header(work: Path, event: dict, original: dict, rows: dict, comparisons: dict,
                              projections: dict, receipts: dict, states: dict) -> list[dict]:
    """Bind the existing re-mined H421 header and its original repair to the real worker."""
    name = "nu63-old-history-root"
    height = ACTIVATION + 1
    control = event["control"]
    old_id, original_id = (bound_raw(work, row) for row in (control, rows[height]))
    old, healthy = (Path(artifact["path"]).read_bytes() for artifact in (old_id, original_id))
    _, old_end = _header(old, 0, len(old))
    _, healthy_end = _header(healthy, 0, len(healthy))
    faulty = projections[control["rawSha256"]]
    original_projection = projections[rows[height]["rawSha256"]]
    require(len(faulty["transactions"]) == 2 and faulty["transactions"] == original_projection["transactions"]
            and old[old_end:] == healthy[healthy_end:] and old[:68] == healthy[:68] and old[100:108] == healthy[100:108],
            f"{name}: wrong commitment fixture changed data outside commitment and mining fields")
    auth, _, _ = _authorization_tree([bytes.fromhex(tx["authDigest"])[::-1] if tx["authDigest"] is not None
                                      else b"\xff" * 32 for tx in faulty["transactions"]])

    def commitment(parent_height):
        root = bytes.fromhex(states[parent_height]["history"]["root"])[::-1]
        return blake2b(root + auth + bytes(32), digest_size=32, person=b"ZcashBlockCommit").digest()

    require(old[68:100] == commitment(height - 2) != commitment(height - 1) == healthy[68:100]
            and faulty["commitment"] == old[68:100][::-1].hex()
            and original_projection["commitment"] == healthy[68:100][::-1].hex(),
            f"{name}: original and re-mined commitments are not distinct old/retained epoch commitments")
    bad_raw, good_raw = control["rawSha256"], rows[height]["rawSha256"]
    submitted = receipts[bad_raw]
    header_job, auth_job = (_one(submitted, kind) for kind in (0, 13))
    require(header_job["mutated"] is False and header_job["merkleRoot"] == faulty["merkleRoot"]
            and auth_job["blockCommitment"] == original_projection["commitment"]
            and all(receipt["ok"] is True and receipt["code"] == "ok" for receipt in submitted)
            and event["observedConsensusNegative"] is True,
            f"{name}: re-mined header did not pass actual PoW/native work before the commitment verdict")
    before, after = (compared(comparisons, height - 1, f"{name}-{suffix}", rows[height - 1]["blockHash"])
                     for suffix in ("before", "after"))
    require(before["snapshots"] == after["snapshots"]
            and before["storedNsmValueBalances"] == after["storedNsmValueBalances"],
            f"{name}: re-mined candidate changed the complete parent snapshot")
    label = "primary-lean"
    capture = SessionCapture.at(work, label)
    raws = (bad_raw, good_raw)
    preparations = capture.select_requests(lambda msg: msg.get("command") == "prepare"
                                           and msg["block"]["rawSha256"] in raws)
    finalizations = capture.select_requests(lambda msg: msg.get("command") == "finalize"
                                             and any(row["job"]["rawSha256"] in raws for row in msg["receipts"]))
    require(len(preparations) == len(finalizations) == 2 and finalizations[0] < preparations[1],
            f"{name}: no actual ordered rejection and healthy repair in the primary worker")
    rejected = {"schemaVersion": 2, "outcome": "rejected", "stage": "finalize", "reasonCode": "commitment"}
    repaired = original["candidate"]["response"]
    require(event["candidate"]["response"] == rejected and repaired["outcome"] == "accepted"
            and repaired["height"] == height and repaired["blockHash"] == rows[height]["blockHash"],
            f"{name}: wrong stage, classification, or healthy H421 repair")
    for raw, prepare, finalize, expected in zip(raws, preparations, finalizations, (rejected, repaired), strict=True):
        request, response, _ = capture.exchange(prepare)
        require(records(request)[0]["block"] == projections[raw] and records(response) ==
                [{"schemaVersion": 2, "outcome": "prepared", "jobs": [row["job"] for row in receipts[raw]]}],
                f"{name}: missing raw-bound preparation with exact successful native schedule")
        request, response, _ = capture.exchange(finalize)
        require(finalize == prepare + 2 and records(request)[0]["receipts"] == receipts[raw]
                and records(response) == [expected],
                f"{name}: captured worker finalization missed the expected verdict")
    return [old_id, original_id, *(identity(path) for path in capture.paths.values()),
            identity(work / "frames" / f"{label}.jsonl")]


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
            and _accepted_outcome(binding["repairResponse"]) == _accepted_outcome(blocks[422]["candidate"]["response"]),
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
    history_frontier = HistoryFrontier(HistoryEpoch(3, BRANCH))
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
        source = history_source(Path(retained_raw["path"]).read_bytes())
        require(source.tx_counts == (
            sum(bool(tx["saplingSpends"] or tx["saplingCommitments"]) for tx in projection["transactions"]),
            len(groups["orchard"]), len(groups["ironwood"]),
        ) and source.action_counts == tuple(
            sum(len(bundle["actions"]) for _, bundle in groups[pool]) for pool in ("orchard", "ironwood")
        ), f"H{height}: native pool counts differ from original transaction occurrences")
        history_frontier, counterfactual = _verify_history_v3(history_frontier, history, state, source, height, tip)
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
    staged = "historyStage" in blocks[ACTIVATION]["candidate"]["response"]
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
            and _accepted_outcome(activation_binding["repairResponse"]) == _accepted_outcome(blocks[420]["candidate"]["response"])
            and activation_binding["controls"] == [
                {"name": name, "job": _job_provenance(_one(activation_jobs, kind)["job"]),
                 "field": field, "before": before, "supplied": supplied,
                 "response": ({"schemaVersion": 2, "outcome": "operational", "reason": "native history receipt malformed"}
                              if staged and reason == "history" else
                              {"schemaVersion": 2, "outcome": "rejected", "stage": "finalize", "reasonCode": reason})}
                for name, kind, field, before, supplied, reason in expected_receipt_poisons],
            "activation receipt controls missed the exact recovery, history format, or authorization failure")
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
        added = {action["nullifier"]: action["nullifier"] for action in transfer[pool]["actions"]}
        require(all(key == value for key, value in before.items())
                and before.keys().isdisjoint(added) and after == before | added,
                f"H424: wrong {pool} nullifier namespace or stored value")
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
    history_classification = {}
    if staged:
        name = "nu63-old-history-root"
        evidence.extend(_check_old_history_header(work, controls[name], blocks[421], rows, comparisons,
                                                 projections, receipts, states))
        history_classification["history-independent-header-commitment"] = 1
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
        **history_classification,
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
