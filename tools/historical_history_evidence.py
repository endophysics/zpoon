"""Bind accepted historical finalizations to a source-derived ZIP 221 history.

This checks construction and installation, not authorization or note-tree
correctness. Post-block pool roots and the ZIP 244 commitment result are
explicitly taken from the bound native jobs actually used by finalization.
"""
from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path

from historical_capture import SessionCapture, records
from historical_nu5_evidence import lines, require
from historical_nu63_evidence import (
    EMPTY_IRONWOOD_ROOT, HistoryEpoch, HistoryFrontier, HistoryNode, _job_provenance, history_source,
)
from observations import identity

MODE = "zip221-checked-v1"
EPOCHS = (
    ("heartwood", 1, 0xf5b9230b), ("canopy", 1, 0xe9ff75a6),
    ("nu5", 2, 0xc2d6d0b4), ("nu6", 2, 0xc8e71055), ("nu6_1", 2, 0x4dec4df0),
    ("nu6_2", 2, 0x5437f330), ("nu6_3", 3, 0x37a5165b), ("nu7", 3, 0x77190ad9),
)
POOLS = (("sapling", 7), ("orchard", 12), ("ironwood", 16))
HISTORY_KINDS = {7, 9, 12, 13, 16}
CONTEXT_KEYS = ("height", "blockHash", "parentHash", "rawSha256", "profileSha256")


@dataclass(frozen=True)
class Call:
    epoch: HistoryEpoch
    phase: int
    role: str
    start: int
    leaves: int
    message: bytes


def _root_calls(frontier: HistoryFrontier, phase: int):
    if not frontier.peaks:
        return
    epoch = frontier.epoch
    root = frontier.peaks[0].node
    for peak in frontier.peaks[1:]:
        yield Call(epoch, phase, "historyBag", 0, peak.span.start + peak.span.leaves,
                   root.preimage(epoch) + peak.node.preimage(epoch))
        root = root.merge(epoch, peak.node)
    yield Call(epoch, phase, "historyRoot", 0, frontier.leaf_count, root.preimage(epoch))


def _carry_calls(frontier: HistoryFrontier, leaf: HistoryNode):
    epoch, size, right = frontier.epoch, 1, leaf
    for peak in reversed(frontier.peaks):
        if peak.span.leaves != size:
            break
        size *= 2
        yield Call(epoch, 1, "historyCarry", peak.span.start, size,
                   peak.node.preimage(epoch) + right.preimage(epoch))
        right = peak.node.merge(epoch, right)


def _wire_item(observed: object, expected: dict) -> bool:
    # Python equates True/1 and 1.0/1; protocol integer fields are exact.
    return observed == expected and all(type(observed[key]) is type(value) for key, value in expected.items())


def _check_stage(context: dict, event_response: dict, frame: dict, calls: list[Call],
                 backend: str, previous_job: int) -> int:
    where = f"H{context['height']}"
    require(event_response == frame and frame.get("outcome") == "accepted"
            and frame.get("height") == context["height"] and frame.get("blockHash") == context["blockHash"],
            f"{where}: staged history event does not match retained accepted finalize frame")
    stage = frame.get("historyStage")
    require(isinstance(stage, dict), f"{where}: accepted finalize omitted staged history")
    job = stage.get("job")
    rounds = stage.get("rounds")
    require(set(stage) == {*CONTEXT_KEYS, "mode", "backend", "job", "rounds"}
            and all(stage.get(key) == context[key] for key in CONTEXT_KEYS) and stage["mode"] == MODE
            and stage["backend"] == backend and type(job) is int and previous_job < job < 2**64,
            f"{where}: foreign or stale staged history context")
    require(isinstance(rounds, list) and len(rounds) == len(calls),
            f"{where}: missing or extra history primitive rounds")
    for number, (round_, call) in enumerate(zip(rounds, calls, strict=True)):
        request = {
            "job": job, "occurrence": call.phase, "stage": call.role, "index": call.start * 2**32 + call.leaves,
            "input": call.message.hex(),
            "personalization": (b"ZcashHistory" + call.epoch.branch.to_bytes(4, "little")).hex(),
        }
        require(isinstance(round_, dict) and set(round_) == {"format", "branchId", "request", "replies"}
                and type(round_["format"]) is int and round_["format"] == call.epoch.format
                and type(round_["branchId"]) is int and round_["branchId"] == call.epoch.branch
                and _wire_item(round_["request"], request),
                f"{where} round {number}: phase, epoch, role, range, or source-derived preimage differs")
        replies = round_["replies"]
        reply = {**request, "digest": call.epoch.digest(call.message).hex()}
        require(isinstance(replies, list) and len(replies) == 1 and _wire_item(replies[0], reply),
                f"{where} round {number}: history reply differs from bound independent BLAKE2b")
    return job


def _finalizations(work: Path) -> tuple[dict, list[dict]]:
    label = "primary-lean"
    capture = SessionCapture.at(work, label)
    accepted = {}
    for sequence in capture.select_requests(lambda row: row.get("command") == "finalize"):
        request, response, _ = capture.exchange(sequence)
        frame, = records(response)
        if frame.get("outcome") == "accepted":
            finalize, = records(request)
            height = frame["height"]
            require(height not in accepted and isinstance(finalize.get("receipts"), list),
                    "duplicate accepted finalize frame or missing receipts")
            accepted[height] = (frame, finalize["receipts"])
    return accepted, _capture_identities(work, label, capture)


def _capture_identities(work: Path, label: str, capture: SessionCapture) -> list[dict]:
    return [identity(path) for path in (*capture.paths.values(), work / "frames" / f"{label}.jsonl")]


def _native_receipts(work: Path) -> tuple[dict, list[dict]]:
    """Index relevant genuine execute replies (the same raw may be retried)."""
    by_raw, evidence = defaultdict(list), []
    for label in ("primary-primitives", "primary-modern-primitives"):
        if not (work / "frames" / f"{label}.jsonl").is_file():
            continue
        capture = SessionCapture.at(work, label)
        for sequence in capture.select_requests(lambda row: row.get("command") == "execute"):
            req, resp, _ = capture.exchange(sequence)
            response, = records(resp)
            if response.get("outcome") != "ok":
                continue
            request, = records(req)
            for i, receipt in enumerate(response.get("receipts", ())):
                job = receipt["job"]
                if job["kind"] in HISTORY_KINDS and receipt.get("ok") is True:
                    require(i < len(request["jobs"]) and job == request["jobs"][i],
                            "native history/pool receipt does not echo the captured execute job")
                    by_raw[job["rawSha256"]].append(receipt)
        evidence.extend(_capture_identities(work, label, capture))
    return by_raw, evidence


def _bound_jobs(context: dict, finalize: list[dict], native: list[dict], kinds: set[int]) -> dict:
    jobs = {}
    for receipt in finalize:
        job = receipt["job"]
        kind = job["kind"]
        if kind in HISTORY_KINDS:
            require(kind not in jobs and receipt.get("ok") is True and job.get("txIndex") == 0
                    and job.get("joinSplitIndex") == 0 and all(job.get(key) == context[key] for key in CONTEXT_KEYS)
                    and receipt in native,
                    f"H{context['height']}: missing, duplicate, foreign or non-native history/pool receipt")
            jobs[kind] = receipt
    require(jobs.keys() == kinds, f"H{context['height']}: missing or unexpected history/pool job kinds")
    return jobs


def _check_commitment(height: int, header_root: str, old: dict | None,
                      epoch: HistoryEpoch, jobs: dict) -> None:
    if old is None:
        require(epoch.format == 1 and header_root == "00" * 32,
                f"H{height}: first history activation lacks the zero header sentinel")
    elif epoch.format == 1:
        require(header_root == old["root"], f"H{height}: V1 header did not commit to retained history")
    else:
        auth = jobs[13]
        require(auth["job"]["history"] == old and auth["blockCommitment"] == header_root,
                f"H{height}: ZIP 244 receipt did not commit to the retained predecessor history")


def _snapshot(work: Path, comparison: dict, context: dict, cache: dict | None, roots: dict) -> list[dict]:
    height = context["height"]
    require(comparison.get("comparisonOutcome") == "identical"
            and comparison.get("snapshotRetention") == "fullRawSnapshots", f"H{height}: missing complete installed state")
    state = comparison["state"]
    metadata = None if cache is None else {key: value for key, value in cache.items() if key != "peaks"}
    require(state.get("tip") == context["blockHash"] and state.get("profileSha256") == context["profileSha256"]
            and state.get("history") == metadata and all(state.get(key) == value for key, value in roots.items()),
            f"H{height}: installed history or pool result differs from the accepted construction")
    found = [row["snapshot"] for row in comparison["snapshots"] if row["source"] == "candidate"]
    require(len(found) == 1, f"H{height}: missing unique candidate snapshot")
    directory = work / "snapshots" / "primary" / f"{height:010d}-accepted" / "candidate"
    state_id, peaks_id = (identity(directory / name) for name in ("state.json", "historyPeaks.jsonl"))
    require(state_id["sha256"] == found[0]["stateSha256"] and json.loads(Path(state_id["path"]).read_bytes()) == state,
            f"H{height}: installed state snapshot differs from its capture")
    hashes = [item["sha256"] for item in found[0]["componentSha256"] if item["component"] == "historyPeaks"]
    require(hashes == [peaks_id["sha256"]]
            and list(lines(Path(peaks_id["path"]))) == ([] if cache is None else cache["peaks"]),
            f"H{height}: installed peak bytes differ from the accepted construction")
    return [state_id, peaks_id]


@dataclass(frozen=True)
class Witness:
    epoch: HistoryEpoch | None = None
    old_epoch: HistoryEpoch | None = None
    leaves: int = 0
    positions: tuple[int, ...] = ()
    ironwood_txs: int = 0
    ironwood_actions: int = 0
    changed_pools: frozenset[str] = frozenset()
    roles: tuple[str, ...] = ()  # Next phase only.


def _require_cases(profile: str, epochs: list[tuple[int, str, HistoryEpoch]], end: int,
                   witnesses: dict[int, Witness]) -> dict[str, int]:
    def at(height):
        return witnesses.get(height, Witness())

    cases = {}
    required_last = {
        "zcash-historical-eras-regtest-v3": "canopy",
        "configured-regtest-nu5": "nu5", "configured-regtest-nu5-sprout": "nu5",
        "configured-regtest-nu63": "nu6_3", "configured-regtest-nu7": "nu7",
        "configured-regtest-nu7-funding": "nu7",
    }.get(profile)
    if required_last is not None:
        require(any(name == required_last and height + 1 <= end for height, name, _ in epochs),
                f"required profile boundary {required_last} or its continuation is missing")
    previous = None
    for height, era, epoch in epochs:
        if height > end:
            break
        before, first = at(height - 1), at(height)
        require(height - 1 in witnesses and before.epoch == previous and first.old_epoch == previous
                and first.epoch == epoch and first.leaves == 1 and first.positions == (0,)
                and first.roles == ("historyRoot",) and (previous is None or previous.branch != epoch.branch),
                f"missing or substituted {era} predecessor/reset witness at H{height}")
        cases[f"{era}-reset"] = height
        if height < end:
            second = at(height + 1)
            require(second.old_epoch == second.epoch == epoch and second.leaves == 2 and second.positions == (2,)
                    and second.roles == ("historyCarry", "historyRoot"), f"missing {era} continuation at H{height + 1}")
            cases[f"{era}-continuation"] = height + 1
        previous = epoch
    if profile in ("configured-regtest-nu63", "configured-regtest-nu7", "configured-regtest-nu7-funding"):
        v3 = HistoryEpoch(3, 0x37a5165b)
        activation, transfer, counts, bagging = (at(h) for h in (420, 424, 428, 430))
        require(activation.epoch == v3 and "ironwood" in activation.changed_pools,
                "H420: missing an actual Ironwood post-block-root change")
        require(transfer.epoch == v3 and {"orchard", "ironwood"} <= transfer.changed_pools,
                "H424: missing Orchard and Ironwood post-block-root changes at the same transition")
        require(counts.epoch == v3 and counts.leaves == 9 and (counts.ironwood_txs, counts.ironwood_actions) == (2, 3),
                "H428: missing distinct Ironwood transaction/action counts")
        require(bagging.epoch == v3 and bagging.leaves == 11 and bagging.positions == (14, 17, 18)
                and bagging.roles == ("historyBag", "historyBag", "historyRoot"),
                "H430: missing three-peak left-bagging witness")
        cases.update({"active-ironwood-root": 420, "dual-active-pool-roots": 424,
                      "ironwood-occurrence-count": 428, "three-peak-bagging": 430})
    if profile in ("configured-regtest-nu7", "configured-regtest-nu7-funding"):
        epoch = HistoryEpoch(3, 0x77190ad9)
        for height, leaves, positions in ((482, 3, (2, 3)), (483, 4, (6,))):
            continued = at(height)
            require(continued.old_epoch == continued.epoch == epoch and continued.leaves == leaves
                    and continued.positions == positions, f"H{height}: missing healthy NU7 history continuation")
        cases["nu7-healthy-continuation"] = 483
    return cases


def _check_activation_controls(work: Path, activation: int, finalized: dict, comparisons: dict,
                               original_calls: dict, backend: str) -> tuple[dict, list[dict]]:
    events = [event for event in lines(work / "events.jsonl") if event["kind"] == "receipt_protocol_checked_history"]
    require(len(events) == 1, "missing or duplicate actual checked history activation receipt controls")
    event, = events
    require(event["acceptedStateUnchangedDuringPoisons"] is True and event["consensusNegativeEvidence"] is False,
            "checked history receipt poisons were misclassified")
    _, healthy = finalized[activation]
    context, calls = original_calls[activation]
    kinds = {receipt["job"]["kind"]: i for i, receipt in enumerate(healthy) if receipt["job"]["kind"] in (9, 12, 16)}
    history = healthy[kinds[9]]["history"]
    root = history["root"]
    entry, = history["peaks"]
    orchard, ironwood = (healthy[kinds[kind]][key] for kind, key in ((12, "orchardRoot"), (16, "ironwoodRoot")))
    require(history["branchId"] == 0x37A5165B and history["leafCount"] == history["nodeCount"] == 1
            and len(entry["entry"]) == 2 * 326 and orchard != ironwood,
            "history activation poisons do not distinguish the original V3 shape or pool roots")
    malformed, disagrees = "native-history-shape", "constructed-history-comparison"
    expected = {
        "history-malformed-native-node-count": (
            1, "nu63_wrong_v3_node_count", malformed, [(9, ("history", "nodeCount"), 2)]),
        "history-malformed-native-entry-width": (
            2, "nu63_wrong_v3_entry_width", malformed, [(9, ("history", "peaks", 0, "entry"), entry["entry"][:2 * 253])]),
        "history-malformed-native-branch": (
            4, "history-malformed-native-branch", malformed, [(9, ("history", "branchId"), 0x77190AD9)]),
        "history-altered-native-result": (
            5, "history-altered-native-result", disagrees, [(9, ("history", "root"), ("1" if root.startswith("0") else "0") + root[1:])]),
        "history-swapped-post-pool-roots": (
            6, "history-swapped-post-pool-roots", disagrees, [(12, ("orchardRoot",), ironwood), (16, ("ironwoodRoot",), orchard)]),
    }
    archive = work / "snapshots/receipt-controls"
    before = {path.name: identity(path) for path in (archive / "nu63-activation-before").iterdir()
              if path.suffix in (".json", ".jsonl")}
    compared = comparisons[activation - 1, "accepted"]
    require(compared["comparisonOutcome"] == "identical" and compared["state"]["tip"] == context["parentHash"],
            "activation poison snapshot is not the genuine predecessor")
    candidate, = [item["snapshot"] for item in compared["snapshots"] if item["source"] == "candidate"]
    expected_snapshot = {"state.json": candidate["stateSha256"], "completion.json": candidate["completionSha256"]}
    expected_snapshot.update({item["component"] + ".jsonl": item["sha256"] for item in candidate["componentSha256"]})
    require({name: row["sha256"] for name, row in before.items()} == expected_snapshot,
            "activation poison omitted or changed a component of the joined predecessor state")
    label = "receipt-controls-nu62-lean"
    capture = SessionCapture.at(work, label)

    def captured_snapshot(sequence: int) -> list[dict]:
        responses = []
        with capture.paths["response"].open("rb") as stream:
            for index in range(sequence, len(capture.frames)):
                frame = capture.frames[index]
                if frame["direction"] != "response":
                    break
                responses.extend(records(capture._read(stream, frame)))
        require(len(responses) >= 2 and responses[0]["outcome"] == "snapshot_begin"
                and responses[-1]["outcome"] == "snapshot_end"
                and all(frame["outcome"] == "snapshot_page" for frame in responses[1:-1]),
                "activation capture lacks a complete accepted-state snapshot")
        return responses

    sequences = capture.select_requests(lambda msg: msg.get("command") == "finalize"
                                        and any(row["job"]["height"] == activation for row in msg["receipts"]))
    preparations = capture.select_requests(lambda msg: msg.get("command") == "prepare"
                                           and msg["block"]["rawSha256"] == context["rawSha256"])
    snapshots = capture.select_requests(lambda msg: msg.get("command") == "snapshot")
    require(len(sequences) == len(preparations) == 8,
            "activation capture lacks each poison, its re-preparation, or the healthy replacement")
    initial_snapshot, = [sequence for sequence in snapshots if preparations[0] < sequence < sequences[0]]
    initial_frames = captured_snapshot(initial_snapshot)
    require(initial_frames[0]["state"] == compared["state"], "activation capture did not snapshot the genuine parent")
    jobs = [receipt["job"] for receipt in healthy]
    original_prepare = None
    observed = []
    for i, (prepare, sequence) in enumerate(zip(preparations, sequences, strict=True)):
        require(prepare < sequence and (i == 0 or sequences[i - 1] < prepare),
                "activation poison lacked re-preparation before its next finalize")
        request, response, _ = capture.exchange(prepare)
        [prepared_request], [prepared_response] = records(request), records(response)
        require(prepared_request["block"]["hash"] == context["blockHash"]
                and prepared_request["block"]["parentHash"] == context["parentHash"]
                and prepared_response["outcome"] == "prepared" and prepared_response["jobs"] == jobs
                and (original_prepare is None or prepared_request == original_prepare),
                "activation poison did not use the exact original prepared candidate and receipt schedule")
        original_prepare = prepared_request
        request, response, _ = capture.exchange(sequence)
        observed.append((records(request)[0]["receipts"], records(response)[0]))
    tail = []
    evidence = [*before.values(), *_capture_identities(work, label, capture)]
    for name, (position, snapshot_name, stage, changes) in expected.items():
        supplied = deepcopy(healthy)
        fields = []
        for kind, keys, wrong in changes:
            receipt = supplied[kinds[kind]]
            target = receipt
            for key in keys[:-1]:
                target = target[key]
            original = target[keys[-1]]
            require(type(wrong) is type(original) and wrong != original, f"{name}: poison does not distinguish")
            target[keys[-1]] = wrong
            fields.append({"field": "/" + "/".join(map(str, keys)), "job": _job_provenance(receipt["job"]),
                           "before": original, "supplied": wrong})
        reason = "native history receipt malformed" if stage == malformed else "history receipt disagrees"
        rejected = {"schemaVersion": 2, "outcome": "operational", "reason": reason}
        require(observed[position] == (supplied, rejected) and observed.count((supplied, rejected)) == 1,
                f"{name}: genuine finalize did not observe the exact poison at {stage}")
        snapshot, = [sequence for sequence in snapshots if sequences[position] < sequence < preparations[position + 1]]
        require(captured_snapshot(snapshot) == initial_frames, f"{name}: captured accepted-state snapshot changed")
        tail.append({"name": name, "stage": stage, "fields": fields, "response": rejected})
        after = {path.name: identity(path) for path in (archive / snapshot_name).iterdir() if path.suffix in (".json", ".jsonl")}
        require(after.keys() == before.keys() and all(after[k]["sha256"] == before[k]["sha256"] for k in before),
                f"{name}: complete accepted snapshot changed")
        evidence.extend(after.values())
    require(event["controls"] == tail and observed[-1] == (healthy, event["repairResponse"]),
            "activation poison receipt or healthy same-worker replacement is missing")
    job = _check_stage(context, event["repairResponse"], observed[-1][1], calls, backend, -1)
    next_context, next_calls = original_calls[activation + 1]
    _, next_receipts = finalized[activation + 1]
    next_sequences = capture.select_requests(lambda msg: msg.get("command") == "finalize" and msg["receipts"] == next_receipts)
    require(len(next_sequences) == 1 and next_sequences[0] > sequences[-1],
            "activation replacement did not continue with the genuine next block in the same worker")
    _, response, _ = capture.exchange(next_sequences[0])
    next_frame, = records(response)
    _check_stage(next_context, next_frame, next_frame, next_calls, backend, job)
    return {name: activation for name in expected}, evidence


def check_history_backend(work: Path, backend: dict, *, retained: Path | None = None) -> list[dict]:
    if retained is None:
        actual = identity(Path(backend["path"]), executable=True)
    else:
        # The transport never restores executable permissions. Frame provenance
        # still uses the original path; read only the independently mapped file.
        actual = {**identity(retained), "path": backend["path"]}
    require(actual == backend, "history backend executable identity changed")
    expected = {key: backend[key] for key in ("bytes", "sha256")}
    evidence = []
    for name in ("identities.json", "identities-after.json"):
        bound = identity(work / name)
        document = json.loads(Path(bound["path"]).read_bytes())
        require(document.get("binaries", {}).get("historyBlake2b") == expected,
                f"{name}: omitted or foreign history backend executable")
        evidence.append(bound)
    return evidence


def qualify_history(work: Path, corpus: Path, profile_data: dict, blocks: dict, comparisons: dict,
                    *, backend: dict, end: int, retained_backend: Path | None = None) -> tuple[dict, list[dict]]:
    """Qualify genuine original blocks in a full-retention staged replay (no writes)."""
    backend_evidence = check_history_backend(work, backend, retained=retained_backend)
    manifest_path = corpus / "manifest.json"
    manifest = json.loads(manifest_path.read_bytes())
    profile = profile_data["profileId"]
    profile_hash = manifest["profileSha256"]
    require(manifest["profileId"] == profile, "history corpus is for a different profile")
    profile_id = identity(work / "inputs" / "profile.json")
    require(profile_id["sha256"] == profile_hash
            and json.loads(Path(profile_id["path"]).read_bytes()) == profile_data,
            "stale or substituted captured history profile")
    archive = work / "inputs" / "corpus"
    manifest_id = identity(manifest_path)
    retained_manifest = identity(archive / "manifest.json")
    require(retained_manifest["sha256"] == manifest_id["sha256"], "stale retained history corpus manifest")
    index_id = identity(corpus / "prefix.index.jsonl")
    retained_index = identity(archive / "prefix.index.jsonl")
    require(retained_index["sha256"] == index_id["sha256"] == manifest["indexSha256"], "stale original history index")
    index = {}
    for row in lines(Path(retained_index["path"])):
        if row["height"] <= end:
            require(row["height"] not in index, "duplicate original history index height")
            index[row["height"]] = row
    finalized, finalize_evidence = _finalizations(work)
    native, native_evidence = _native_receipts(work)
    evidence = [backend, *backend_evidence, profile_id, manifest_id, retained_manifest, index_id, retained_index,
                *finalize_evidence, *native_evidence]
    require(finalized.keys() == set(range(1, end + 1)) and all(height in blocks for height in finalized),
            "original history finalization inventory is incomplete or has foreign heights")
    require(index.keys() == set(range(end + 1)), "original history source index is not contiguous")
    selected = {end, *(h for h in manifest["selectedSnapshots"] if 0 < h <= end)}
    require(all((h, "accepted") in comparisons for h in selected), "selected installed history snapshots are missing")
    schedule = profile_data["consensus"]["activations"]
    epochs = [(schedule[era], era, HistoryEpoch(version, branch)) for era, version, branch in EPOCHS
              if schedule.get(era) is not None]
    activation = {height: epoch for height, _, epoch in epochs}
    require(list(activation) == sorted(activation) and len(activation) == len(epochs), "ambiguous history epochs")
    retained = archive.resolve()
    witnesses = {0: Witness()}
    frontier = cache = None
    previous_roots = {}
    job = total_rounds = active = 0
    control_height = schedule.get("nu6_3") if profile == "configured-regtest-nu63" else None
    control_calls = {}
    for height in range(1, end + 1):
        event, row = blocks[height], index[height]
        frame, finalize = finalized[height]
        context = {key: event[key] for key in CONTEXT_KEYS if key != "profileSha256"} | {"profileSha256": profile_hash}
        require(context["height"] == height and context["blockHash"] == row["blockHash"]
                and context["parentHash"] == index[height - 1]["blockHash"] and context["rawSha256"] == row["rawSha256"]
                and event["candidate"]["outcome"] == "accepted" and event["references"]
                and all(peer.get("outcome") == "accepted" and peer.get("blockHash") == context["blockHash"]
                        and peer.get("height") == height for peer in event["references"]),
                f"H{height}: missing original or independent acceptance binding")
        path = (retained / row["path"]).resolve(strict=True)
        require(path.is_relative_to(retained), f"H{height}: raw escapes retained corpus")
        raw = path.read_bytes()
        require(sha256(raw).hexdigest() == context["rawSha256"], f"H{height}: stale original block bytes")
        evidence.append({"path": str(path), "bytes": len(raw), "sha256": context["rawSha256"]})
        before_epoch = frontier.epoch if frontier is not None else None
        epoch = activation.get(height, before_epoch)
        calls = [] if frontier is None else list(_root_calls(frontier, 0))
        next_roles, roots, changed = (), {}, frozenset()
        ironwood_txs = ironwood_actions = 0
        if epoch is not None:
            kinds = {9, *(kind for _, kind in POOLS[:epoch.format])}
            if epoch.format >= 2:
                kinds.add(13)
            jobs = _bound_jobs(context, finalize, native.get(context["rawSha256"], []), kinds)
            _check_commitment(height, raw[68:100][::-1].hex(), cache, epoch, jobs)
            reset = height in activation
            append = jobs[9]
            require(append["job"]["history"] == (None if reset else cache),
                    f"H{height}: native append did not use the exact retained history or reset input")
            for pool, kind in POOLS[:epoch.format]:
                key = pool + "Frontier"
                require(append["job"].get(key) == jobs[kind]["job"].get(key),
                        f"H{height}: history did not use the actual {pool} input frontier")
                roots[pool + "Root"] = jobs[kind][pool + "Root"]
            source = history_source(raw)
            require(source.block_hash[::-1].hex() == context["blockHash"], f"H{height}: original header hash differs")
            ironwood_txs, ironwood_actions = source.tx_counts[2], source.action_counts[1]
            if epoch.format == 3 and before_epoch.format == 2:
                # First Ironwood activation compares the real receipt with the
                # protocol empty root, not merely with an absent predecessor field.
                previous_roots["ironwoodRoot"] = EMPTY_IRONWOOD_ROOT[::-1].hex()
            changed = frozenset(pool for i, (pool, _) in enumerate(POOLS[:epoch.format])
                                if source.tx_counts[i] and roots[pool + "Root"] != previous_roots.get(pool + "Root"))
            leaf = source.leaf(height, tuple(bytes.fromhex(value)[::-1] for value in roots.values()), epoch)
            base = HistoryFrontier(epoch) if reset else frontier
            next_calls = list(_carry_calls(base, leaf))
            frontier = base.append(leaf)
            next_calls.extend(_root_calls(frontier, 1))
            calls.extend(next_calls)
            next_roles = tuple(call.role for call in next_calls)
            cache = frontier.cache()
            require(append["history"] == cache, f"H{height}: native result differs from the full source-derived history cache")
            active += 1
        else:
            require(not any(receipt["job"]["kind"] in (9, 13) for receipt in finalize),
                    f"H{height}: premature history job before Heartwood")
        job = _check_stage(context, event["candidate"]["response"], frame, calls, backend["path"], job)
        if control_height is not None and height in (control_height, control_height + 1):
            control_calls[height] = (context, calls)
        total_rounds += len(calls)
        if (height, "accepted") in comparisons:
            evidence.extend(_snapshot(work, comparisons[height, "accepted"], context, cache, roots))
        witnesses[height] = Witness(epoch, before_epoch, 0 if cache is None else cache["leafCount"],
                                    () if cache is None else tuple(peak["index"] for peak in cache["peaks"]),
                                    ironwood_txs, ironwood_actions, changed, next_roles)
        previous_roots = roots
    cases = _require_cases(profile, epochs, end, witnesses)
    poisons = {}
    if control_height is not None:
        poisons, bound = _check_activation_controls(work, control_height, finalized, comparisons, control_calls, backend["path"])
        evidence.extend(bound)
    return {"mode": MODE, "backend": backend, "profileSha256": profile_hash, "finalizations": end,
            "activeFinalizations": active, "rounds": total_rounds, "cases": cases, "receiptPoisons": poisons}, evidence
