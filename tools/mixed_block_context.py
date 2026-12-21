"""Retained-context qualification for the source-bound mixed block endpoint."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, replace
from hashlib import blake2b, sha256
import json
import shlex
import sys
from pathlib import Path
from typing import Any, Iterable

from historical_capture import SessionCapture, records
from historical_mixed_block_commitments import (
    NOTE_COMPARISON_CONTROLS, NOTE_PREFLIGHT_CASES, NOTE_PREFLIGHT_FAMILY, check_note_trace, compare_native,
    note_tree_args,
)
from historical_note_tree_reference import DEPTH, EMPTY_VECTOR_LE, PerfectTree, decode_frontier, encode_frontier, read_node
from note_tree_schedule import check_schedule
from historical_v5_bytes import _strict_equal, _strict_load
from mixed_block_reference import evaluate, expected_trace
from observations import fresh_pass, identity, source_closure
from qualification import QualificationError, require, run_process
from v6_reference import V6_GROUP_ID, V6_VERSION_WORD
from zip244_reference import parse as parse_v5

Json = dict[str, Any]

Transition = tuple[bytes, Json, bytes, Json, bytes, Json]


@dataclass(frozen=True)
class _Stage:
    lane: str
    observation: Json
    runtime: Path
    corpus: Path
    manifest: Json
    profile: Json
    index: dict[int, Json]
    controls: dict[str, Json]
    transitions: dict[int, Transition]
    states: dict[int, Json]
    snapshots: dict[int, Json]
    snapshot_offsets: dict[int, list[int]]


@dataclass(frozen=True)
class ContextInvocation:
    """One original-byte call, its restored parent, and its expected state transition."""

    identifier: str
    lane: str
    height: int
    request: Json
    reference_request: Json
    prefix: Path
    received_at: int
    finalize: Path | None
    before: Json
    effective: Json
    after: Json | None
    header_rule: str
    branch: int
    history_reset: bool
    original: Json
    receipts: tuple[Json, ...]
    stage: _Stage


@dataclass(frozen=True)
class ContextEvidence:
    """Contextual invocations plus the ordinary gate-shaped receipt collections."""

    families: dict[str, int]
    cases: list[Json]
    artifacts: list[Json]
    launches: list[Json]


# These names are evidence identities, not labels used to infer a successful phase.
IDS = {
    "heartwood": "mixed-block-heartwood-sentinel",
    "canopy": "mixed-block-canopy-old-parent",
    "before": "mixed-block-nu5-before",
    "at": "mixed-block-nu5-at",
    "after": "mixed-block-nu5-after-all-pre-v5",
    "mixed": "configured-regtest-nu5-h34-mixed-v4-v5",
    "branch": "mixed-block-nu5-wrong-branch",
    "nu6": "mixed-block-nu6-reset-old-parent",
    "missing": "mixed-block-missing-parent",
    "foreign": "mixed-block-foreign-parent",
    "transaction_root": "mixed-block-header-transaction-root",
    "terminator": "mixed-block-nonzero-terminator",
    "echo": "mixed-block-echo-truthful",
    "poison": "mixed-block-native-combined-receipt-poison",
    "healthy": "mixed-block-native-combined-receipt-healthy",
    "followup": "mixed-block-native-combined-receipt-followup",
    "continuation": "mixed-block-live-continuation",
    "continuation_reset": "mixed-block-live-continuation-reset-control",
    "nu63_before": "configured-regtest-nu63-h419-before-v6-activation",
    "v6_before_activation": "mixed-block-nu63-v6-before-activation",
    "nu63_activation": "configured-regtest-nu63-h420-v6-ironwood",
    "nu63_mixed": "configured-regtest-nu63-h422-mixed-v5-v6",
    "nu63_dual": "configured-regtest-nu63-h424-dual-v6-orchard-ironwood",
    "nu7_mixed": "configured-regtest-nu7-h481-mixed-v5-v6",
    "nu7_v4_retirement": "mixed-block-nu7-v4-post-activation",
    "v6_branch": "mixed-block-nu63-v6-wrong-branch",
    "v5_branch": "mixed-block-nu63-v5-wrong-branch",
    "v6_child_history": "mixed-block-nu63-activation-child-history-root",
    "v6_missing": "mixed-block-v6-missing-parent",
    "v6_foreign": "mixed-block-v6-foreign-parent",
    "v6_transaction_root": "mixed-block-v6-header-transaction-root",
    "v6_terminator": "mixed-block-v6-nonzero-terminator",
    "v6_poison": "mixed-block-nu63-v6-combined-receipt-poison",
    "v6_healthy": "mixed-block-nu63-v6-combined-receipt-healthy",
    "v6_followup": "mixed-block-nu63-v6-combined-receipt-followup",
    "v6_continuation": "mixed-block-nu63-v6-live-continuation",
    "v6_continuation_reset": "mixed-block-nu63-v6-live-continuation-reset-control",
    "received_early": "mixed-block-nu63-received-too-early",
    "v5_orchard_inflow": "mixed-block-nu63-v5-orchard-inflow",
    "v5_orchard_coinbase": "mixed-block-nu63-v5-orchard-coinbase",
    "history_native_shape": "mixed-block-v6-history-native-shape",
    "history_disagreement": "mixed-block-v6-history-disagreement",
    "history_parent_foreign": "mixed-block-v6-history-parent-foreign-echo",
    "history_next_malformed": "mixed-block-v6-history-next-malformed",
    "history_next_eof": "mixed-block-v6-history-next-eof",
}


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")


def _dump_lines(path: Path, rows: Iterable[object]) -> None:
    with path.open("xb") as stream:
        for row in rows:
            stream.write(json.dumps(row, sort_keys=True, separators=(",", ":")).encode("utf-8"))
            stream.write(b"\n")


def _load(path: Path, label: str) -> Json:
    try:
        value = _strict_load(path.read_text(encoding="utf-8"), label)
    except (OSError, UnicodeError) as error:
        raise QualificationError(f"{label}: cannot read strict JSON: {error}") from error
    require(isinstance(value, dict), f"{label}: expected JSON object")
    return value


def _jsonl_records(raw: bytes, label: str) -> list[Any]:
    if not raw:
        return []
    require(raw.endswith(b"\n"), f"{label}: JSONL is not LF-terminated")
    result = []
    for number, line in enumerate(raw[:-1].split(b"\n"), 1):
        require(line and not line.endswith(b"\r"), f"{label}: malformed line {number}")
        result.append(_strict_load(line.decode("utf-8"), f"{label}[{number}]"))
    return result


def _rows(path: Path, label: str) -> list[Json]:
    try:
        raw = path.read_bytes()
    except OSError as error:
        raise QualificationError(f"{label}: cannot read JSONL: {error}") from error
    require(raw, f"{label}: JSONL is not LF-terminated")
    result = _jsonl_records(raw, label)
    for number, value in enumerate(result, 1):
        require(isinstance(value, dict), f"{label}: line {number} is not an object")
    return result


def _hex32(value: object, label: str) -> str:
    require(isinstance(value, str) and len(value) == 64 and value == value.lower()
            and all(character in "0123456789abcdef" for character in value), f"{label}: expected lowercase Hash32")
    return value


def _bound(stage: Json, path: Path, label: str) -> Json:
    actual = identity(path)
    listed = [*stage.get("inputs", ()), *stage.get("evidence", ()), *stage.get("executables", ())]
    require(any(item == actual for item in listed), f"{label}: {path.name} was not sealed by the fresh observation")
    return actual


def _stage_row(path: Path, lane: str, *, contract: str, source: str, toolchains: Json) -> Json:
    report = _load(path, f"{lane} observation")
    rows = report.get("observations") if "observations" in report else [report]
    require(isinstance(rows, list), f"{lane} observation: missing observations")
    selected = [row for row in rows if isinstance(row, dict) and row.get("scenario") == lane]
    require(len(selected) == 1, f"{lane} observation: expected one {lane} row")
    row = selected[0]
    require(fresh_pass(row, contract=contract, source=source, toolchains=toolchains),
            f"{lane} observation is stale, substituted, or did not pass")
    require(row.get("workload") == "bounded-verification", f"{lane} observation is not the ordinary bounded run")
    return row


def _profile(root: Path, row: Json, name: str) -> Json:
    path = root / "profiles" / f"{name}.json"
    _bound(row, path, f"{name} profile")
    profile = _load(path, f"{name} profile")
    require(profile.get("profileId") == name and profile.get("network", {}).get("kind") == "configured_regtest",
            f"{name}: unexpected contextual deployment")
    return profile


def _corpus(arguments: Any, row: Json, name: str) -> tuple[Path, Json, dict[int, Json], dict[str, Json]]:
    root = Path(arguments.inputs).resolve(strict=True)
    return _corpus_at(root / "corpora" / name, row, name)


def _corpus_at(corpus: Path, row: Json, name: str) -> tuple[Path, Json, dict[int, Json], dict[str, Json]]:
    manifest_path, index_path, controls_path = (corpus / part for part in
                                                 ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
    manifest = _load(manifest_path, f"{name} manifest")
    for path in (manifest_path, index_path, controls_path):
        _bound(row, path, f"{name} corpus")
    require(manifest.get("profileId") == f"configured-regtest-{name}", f"{name}: profile identity differs")
    _hex32(manifest.get("profileSha256"), f"{name}: profile SHA")
    require(identity(index_path)["sha256"] == manifest.get("indexSha256"), f"{name}: index SHA differs")
    require(identity(controls_path)["sha256"] == manifest.get("controlsSha256"), f"{name}: controls SHA differs")
    entries = _rows(index_path, f"{name} prefix index")
    index = {entry.get("height"): entry for entry in entries if type(entry.get("height")) is int}
    first, last = manifest.get("firstHeight"), manifest.get("lastHeight")
    require(type(first) is int and type(last) is int and first == 0 and set(index) == set(range(last + 1)),
            f"{name}: original index is not contiguous")
    for height, entry in index.items():
        require(set(entry) == {"height", "blockHash", "rawSha256", "path"} and entry["height"] == height,
                f"{name}: malformed original index H{height}")
        _hex32(entry["blockHash"], f"{name} H{height} block hash")
        _hex32(entry["rawSha256"], f"{name} H{height} raw SHA")
        require(isinstance(entry["path"], str) and entry["path"].startswith("blocks/"),
                f"{name} H{height}: original path escapes blocks")
    controls = {}
    for control in _rows(controls_path, f"{name} controls index"):
        control_name = control.get("name")
        require(isinstance(control_name, str) and control_name and control_name not in controls,
                f"{name}: duplicate or unnamed control")
        controls[control_name] = control
    return corpus, manifest, index, controls


def _raw(corpus: Path, entry: Json, label: str) -> bytes:
    relative = entry.get("path")
    require(isinstance(relative, str), f"{label}: raw path missing")
    path = (corpus / relative).resolve(strict=True)
    require(path.is_relative_to(corpus.resolve()), f"{label}: raw path escapes corpus")
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == entry.get("rawSha256"), f"{label}: original raw SHA differs")
    return raw


def _exchange(capture: SessionCapture, sequence: int, label: str) -> tuple[bytes, Json, bytes, Json]:
    sent, received, _ = capture.exchange(sequence)
    request, = records(sent)
    response, = records(received)
    require(isinstance(request, dict) and isinstance(response, dict), f"{label}: malformed captured exchange")
    return sent, request, received, response


def _transitions(capture: SessionCapture, corpus: Path, index: dict[int, Json],
                 manifest: Json, lane: str) -> dict[int, Transition]:
    """Recover only accepted original initialize/prepare/finalize triplets.

    The capture index, rather than a loose pairing of JSONL lines, binds every
    selected frame to the recorded byte stream and excludes snapshot commands.
    """
    initial = []
    heights = {row["rawSha256"]: height for height, row in index.items()}
    require(len(heights) == len(index), f"{lane}: repeated original block identity")
    prepared: dict[int, list[Transition]] = {height: [] for height in index}
    for frame in capture.frames:
        if frame.get("direction") != "request":
            continue
        sequence = frame.get("sequence")
        require(type(sequence) is int, f"{lane}: untyped capture sequence")
        sent, request, received, response = _exchange(capture, sequence, f"{lane} frame {sequence}")
        command = request.get("command")
        if command == "initialize":
            initial.append((sent, request, received, response))
            continue
        if command != "prepare" or response.get("outcome") != "prepared":
            continue
        block = request.get("block")
        if not isinstance(block, dict):
            continue
        raw_sha = block.get("rawSha256")
        height = heights.get(raw_sha) if isinstance(raw_sha, str) else None
        if height is None:
            continue
        next_sent, finalize, next_received, accepted = _exchange(capture, sequence + 2, f"{lane} finalize {sequence}")
        if finalize.get("command") != "finalize" or accepted.get("outcome") != "accepted":
            continue
        require(accepted.get("height") == height and accepted.get("blockHash") == index[height]["blockHash"],
                f"{lane}: accepted H{height} response names a different original")
        prepared[height].append((sent, request, next_sent, finalize, next_received, accepted))
    canonical_initial = []
    for sent, request, received, response in initial:
        if (response.get("outcome") == "initialized" and request.get("profileId") == manifest["profileId"]
                and request.get("profileSha256") == manifest["profileSha256"] and isinstance(request.get("block"), dict)
                and request["block"].get("rawSha256") == index[0]["rawSha256"]):
            canonical_initial.append((sent, request, received, response))
    require(len(canonical_initial) == 1, f"{lane}: missing unique original initialization")
    initialize = canonical_initial[0]
    result = {}
    for height in index:
        if height == 0:
            continue
        choices = prepared[height]
        require(len(choices) == 1, f"{lane}: original H{height} lacks one accepted prepare/finalize exchange")
        prepare = choices[0]
        raw = _raw(corpus, index[height], f"{lane} H{height}")
        block = prepare[1]["block"]
        require(block.get("rawSha256") == sha256(raw).hexdigest() and block.get("hash") == index[height]["blockHash"],
                f"{lane} H{height}: captured preparation does not bind the original raw block")
        if height > 0:
            require(block.get("parentHash") == index[height - 1]["blockHash"],
                    f"{lane} H{height}: captured preparation has a foreign parent")
        receipts = prepare[3].get("receipts")
        require(isinstance(receipts, list) and receipts, f"{lane} H{height}: accepted original has no native receipts")
        for receipt in receipts:
            job = receipt.get("job") if isinstance(receipt, dict) else None
            require(isinstance(receipt, dict) and receipt.get("ok") is True and receipt.get("code") == "ok"
                    and isinstance(job, dict) and all(job.get(key) == value for key, value in {
                        "height": height, "parentHash": index[height - 1]["blockHash"],
                        "blockHash": index[height]["blockHash"], "rawSha256": index[height]["rawSha256"],
                        "profileSha256": manifest["profileSha256"],
                    }.items()), f"{lane} H{height}: native receipt lacks exact successful original association")
        result[height] = prepare
    # The unchanged worker must decode exactly the original block for every
    # frame we replay into a parent prefix; a DTO from another source is fatal.
    init_block = initialize[1]["block"]
    init_raw = _raw(corpus, index[0], f"{lane} H0")
    require(init_block.get("rawSha256") == sha256(init_raw).hexdigest() and init_block.get("hash") == index[0]["blockHash"],
            f"{lane}: initialize does not bind original genesis")
    result[0] = (initialize[0], initialize[1], b"", {}, b"", initialize[3])
    return result


def _states(runtime: Path, index: dict[int, Json], manifest: Json, lane: str) -> tuple[dict[int, Json], dict[int, Json]]:
    events_path = runtime / "events.jsonl"
    rows = _rows(events_path, f"{lane} events")
    selected: dict[int, Json] = {}
    snapshots_by_height: dict[int, Json] = {}
    for event in rows:
        # Bind the same uninterrupted lane used by the primary worker frames.
        # The independently interrupted and resumed lanes also compare H0 onward.
        if (event.get("lane") != "primary" or event.get("kind") != "complete_state_equal"
                or event.get("label") != "accepted"):
            continue
        height, state = event.get("height"), event.get("state")
        require(type(height) is int and isinstance(state, dict) and height in index,
                f"{lane}: malformed primary accepted state comparison")
        require(event.get("comparisonOutcome") == "identical" and event.get("snapshotRetention") == "fullRawSnapshots",
                f"{lane} H{height}: selected state was not fully compared")
        require(state.get("height") == height and state.get("tip") == index[height]["blockHash"],
                f"{lane} H{height}: compared state does not bind the original tip")
        require(state.get("profileId") == manifest["profileId"] and state.get("profileSha256") == manifest["profileSha256"],
                f"{lane} H{height}: compared state uses a different profile")
        snapshots = event.get("snapshots")
        require(isinstance(snapshots, list), f"{lane} H{height}: compared snapshot receipts are absent")
        candidate = [row for row in snapshots if isinstance(row, dict) and row.get("source") == "candidate"
                     and isinstance(row.get("snapshot"), dict)]
        require(len(candidate) == 1 and any(isinstance(row, dict) and isinstance(row.get("source"), str)
                                             and row["source"].endswith("-reference") for row in snapshots),
                f"{lane} H{height}: retained state was not compared to a reference snapshot")
        snapshot = candidate[0]["snapshot"]
        snapshot_identity = snapshot.get("identity")
        require(isinstance(snapshot_identity, dict) and snapshot_identity.get("height") == height
                and snapshot_identity.get("tip") == state.get("tip"),
                f"{lane} H{height}: candidate snapshot does not bind the compared state")
        _hex32(snapshot.get("stateSha256"), f"{lane} H{height} candidate snapshot SHA")
        require(height not in selected, f"{lane} H{height}: duplicate accepted state comparison")
        selected[height] = state
        snapshots_by_height[height] = snapshot
    return selected, snapshots_by_height


def _snapshot_offsets(path: Path) -> dict[int, list[int]]:
    """Index the start of each snapshot once; do not decode unrelated snapshot pages."""
    starts: dict[int, list[int]] = {}
    offset = 0
    with path.open("rb") as stream:
        for line in stream:
            if b'"snapshot_begin"' in line:
                row, = records(line)
                if row.get("outcome") == "snapshot_begin":
                    state = row.get("state")
                    require(isinstance(state, dict) and type(state.get("height")) is int,
                            "fresh primary snapshot has no typed height")
                    starts.setdefault(state["height"], []).append(offset)
            offset += len(line)
    return starts


def _open_stage(root: Path, arguments: Any, *, lane: str, corpus_name: str, observation: Path,
                contract: str, source: str, toolchains: Json) -> _Stage:
    row = _stage_row(observation, lane, contract=contract, source=source, toolchains=toolchains)
    receipt = row.get("receipt")
    require(isinstance(receipt, dict) and isinstance(receipt.get("path"), str), f"{lane}: missing runtime receipt")
    receipt_path = Path(receipt["path"])
    require(identity(receipt_path) == receipt, f"{lane}: runtime receipt changed")
    runtime = receipt_path.parent
    profile = _profile(root, row, lane)
    corpus, manifest, index, controls = _corpus(arguments, row, corpus_name)
    require(manifest.get("profileId") == profile.get("profileId")
            and identity(root / "profiles" / f"{lane}.json")["sha256"] == manifest.get("profileSha256"),
            f"{lane}: corpus/profile identity differs")
    for name in ("primary-lean.stdin.raw", "primary-lean.stdout.raw"):
        _bound(row, runtime / "logs" / name, f"{lane} retained protocol")
    _bound(row, runtime / "frames" / "primary-lean.jsonl", f"{lane} retained protocol")
    _bound(row, runtime / "events.jsonl", f"{lane} retained events")
    capture = SessionCapture.at(runtime, "primary-lean")
    transitions = _transitions(capture, corpus, index, manifest, lane)
    states, snapshots = _states(runtime, index, manifest, lane)
    offsets = _snapshot_offsets(capture.paths["response"])
    return _Stage(lane, row, runtime, corpus, manifest, profile, index, controls, transitions, states, snapshots, offsets)


def _state_view(state: Json, manifest: Json, label: str) -> Json:
    history = state.get("history")
    if history is None:
        root, branch, leaves = None, None, None
    else:
        require(isinstance(history, dict), f"{label}: untyped history state")
        root = _hex32(history.get("root"), f"{label}: history root")
        branch, leaves = history.get("branchId"), history.get("leafCount")
        require(type(branch) is int and type(leaves) is int and leaves >= 0, f"{label}: history metadata differs")
    result = {"height": state.get("height"), "tip": state.get("tip"), "profile": state.get("profileId"),
              "profileSha256": state.get("profileSha256"), "historyRoot": root,
              "historyBranch": branch, "historyLeaves": leaves}
    require(result["profile"] == manifest["profileId"] and result["profileSha256"] == manifest["profileSha256"]
            and type(result["height"]) is int and _hex32(result["tip"], f"{label}: tip") == result["tip"],
            f"{label}: contextual state is incomplete")
    return result


def _policy(profile: Json, height: int) -> tuple[str, int, bool]:
    activations = profile.get("consensus", {}).get("activations", {})
    require(isinstance(activations, dict), "context profile lacks activation schedule")
    ordered = (("nu7", 0x77190AD9, "history-and-authorization"),
               ("nu6_3", 0x37A5165B, "history-and-authorization"),
               ("nu6_2", 0x5437F330, "history-and-authorization"),
               ("nu6_1", 0x4DEC4DF0, "history-and-authorization"),
               ("nu6", 0xC8E71055, "history-and-authorization"),
               ("nu5", 0xC2D6D0B4, "history-and-authorization"),
               ("canopy", 0xE9FF75A6, "parent-history"),
               ("heartwood", 0xF5B9230B, "parent-history"),
               ("blossom", 0x2BB40E60, "sapling"),
               ("sapling", 0x76B809BB, "sapling"),
               ("overwinter", 0x5BA81B19, "unchecked"))
    era, branch, rule = next(((name, branch, rule) for name, branch, rule in ordered
                              if type(activations.get(name)) is int and height >= activations[name]),
                             ("sprout", 0, "unchecked"))
    if era == "heartwood" and height == activations["heartwood"]:
        rule = "activation-zero"
    reset = any(activations.get(name) == height
                for name in ("heartwood", "canopy", "nu5", "nu6", "nu6_1", "nu6_2", "nu6_3", "nu7"))
    return rule, branch, reset



def _snapshot_frames(stage: _Stage, height: int, label: str) -> list[Json]:
    receipt = stage.snapshots.get(height)
    require(isinstance(receipt, dict), f"{label}: fresh snapshot receipt is absent")
    snapshot_root = stage.runtime / "snapshots" / "primary" / f"{height:010d}-accepted" / "candidate"
    state_path, completion_path = snapshot_root / "state.json", snapshot_root / "completion.json"
    require(sha256(state_path.read_bytes()).hexdigest() == receipt.get("stateSha256"),
            f"{label}: fresh snapshot state file differs from its receipt")
    require(sha256(completion_path.read_bytes()).hexdigest() == receipt.get("completionSha256"),
            f"{label}: fresh snapshot completion file differs from its receipt")
    state = _load(state_path, f"{label} fresh snapshot state")
    completion = _load(completion_path, f"{label} fresh snapshot completion")
    require(state.get("height") == height and state.get("tip") == stage.index[height]["blockHash"]
            and state.get("profileId") == stage.manifest["profileId"]
            and state.get("profileSha256") == stage.manifest["profileSha256"],
            f"{label}: fresh snapshot state has a foreign identity")
    components = receipt.get("componentSha256")
    require(isinstance(components, list) and components, f"{label}: fresh snapshot component receipts are absent")
    expected_entries: dict[str, list[Any]] = {}
    for component in components:
        require(isinstance(component, dict) and isinstance(component.get("component"), str)
                and isinstance(component.get("sha256"), str), f"{label}: malformed fresh component receipt")
        name = component["component"]
        path = snapshot_root / f"{name}.jsonl"
        raw = path.read_bytes()
        require(name not in expected_entries and sha256(raw).hexdigest() == component["sha256"],
                f"{label}: fresh snapshot component differs from its receipt")
        expected_entries[name] = _jsonl_records(raw, f"{label} fresh snapshot {name}")
    raw_path = stage.runtime / "logs" / "primary-lean.stdout.raw"
    candidates: list[list[Json]] = []
    with raw_path.open("rb") as stream:
        for offset in stage.snapshot_offsets.get(height, ()):
            stream.seek(offset)
            begin, = records(stream.readline())
            if begin.get("state") != state:
                continue
            frames = [begin]
            for line in stream:
                row, = records(line)
                require(row.get("outcome") in {"snapshot_page", "snapshot_end"},
                        f"{label}: interrupted fresh primary snapshot")
                frames.append(row)
                if row["outcome"] == "snapshot_end":
                    candidates.append(frames)
                    break
            else:
                raise QualificationError(f"{label}: fresh snapshot is missing its terminal frame")
    require(candidates, f"{label}: fresh snapshot frames are absent")
    for frames in candidates:
        begin, end = frames[0], frames[-1]
        require(set(begin) == {"schemaVersion", "outcome", "state", "storedNsmValueBalance"}
                and begin.get("schemaVersion") == 2 and begin.get("outcome") == "snapshot_begin"
                and begin.get("state") == state and type(begin.get("storedNsmValueBalance")) is int,
                f"{label}: malformed fresh snapshot start")
        _strict_equal(end, completion, f"{label}.fresh-snapshot-end")
        recovered: dict[str, list[Any]] = {name: [] for name in expected_entries}
        ordinals = {name: 0 for name in expected_entries}
        for page in frames[1:-1]:
            name, ordinal, entries = page.get("component"), page.get("ordinal"), page.get("entries")
            require(set(page) == {"schemaVersion", "outcome", "component", "ordinal", "entries"}
                    and page.get("schemaVersion") == 2 and page.get("outcome") == "snapshot_page"
                    and name in recovered and ordinal == ordinals[name] and isinstance(entries, list) and entries,
                    f"{label}: malformed fresh snapshot page")
            ordinals[name] += 1
            recovered[name].extend(entries)
        for name, entries in expected_entries.items():
            _strict_equal(recovered[name], entries, f"{label}.fresh-snapshot-{name}")
    for frames in candidates[1:]:
        _strict_equal(frames, candidates[0], f"{label}.duplicate-fresh-snapshot")
    return candidates[0]


def _prefix(stage: _Stage, output: Path, identifier: str, height: int, *,
            completion: bool = True) -> tuple[Path, Path | None, int, tuple[Json, ...]]:
    require(1 <= height <= stage.manifest["lastHeight"], f"{identifier}: target height is outside retained originals")
    require(height - 1 in stage.states and (not completion or height in stage.states),
            f"{identifier}: contextual state is absent")
    prefix = output / f"{identifier}.prefix.jsonl"
    frames: list[bytes] = []
    initialization = stage.transitions[0]
    frames.append(initialization[0])
    for current in range(1, height):
        prepare = stage.transitions[current]
        frames.extend((prepare[0], prepare[2]))
    require(len(frames) <= 1024, f"{identifier}: original parent prefix exceeds the probe frame bound")
    with prefix.open("xb") as stream:
        for frame in frames:
            require(frame.endswith(b"\n"), f"{identifier}: captured parent frame is not LF-terminated")
            stream.write(frame)
    target = stage.transitions[height]
    prepare = target[1]
    received_at = prepare.get("receivedAt")
    require(type(received_at) is int and 0 <= received_at < 2 ** 64, f"{identifier}: target received time differs")
    finalize: Path | None = None
    if completion:
        finalize = output / f"{identifier}.finalize.jsonl"
        require(target[2].endswith(b"\n"), f"{identifier}: target finalize frame is not LF-terminated")
        with finalize.open("xb") as stream:
            stream.write(target[2])
    receipts = target[3].get("receipts")
    require(isinstance(receipts, list), f"{identifier}: target receipts are absent")
    return prefix, finalize, received_at, tuple(receipts)


def _request(identifier: str, raw: bytes, *, job: int, parent: str | None = None) -> Json:
    return {"id": identifier, "job": job, "sourceHex": raw.hex(), "start": 0, "limit": len(raw),
            "parentHistoryRoot": parent}


def _record_expected(output: Path, invocation: ContextInvocation) -> Json:
    reference = evaluate(invocation.reference_request)
    trace = expected_trace(invocation.reference_request, reference)
    path = output / f"{invocation.identifier}.expected.json"
    _dump(path, {"invocation": {"id": invocation.identifier, "lane": invocation.lane,
                                  "height": invocation.height, "request": invocation.request,
                                  "restored": invocation.before, "effective": invocation.effective,
                                  "after": invocation.after, "headerRule": invocation.header_rule,
                                  "branch": invocation.branch, "historyReset": invocation.history_reset,
                                  "source": invocation.original},
                 "reference": reference, "expectedTrace": trace})
    return {"reference": reference, "trace": trace, "artifact": identity(path)}


def _assert_trace(trace: object, label: str) -> None:
    require(isinstance(trace, list) and trace, f"{label}: primitive trace is absent")
    for group_number, group in enumerate(trace):
        require(isinstance(group, dict) and set(group) == {"requests", "replies"}
                and isinstance(group["requests"], list) and isinstance(group["replies"], list)
                and len(group["requests"]) == len(group["replies"]), f"{label}: malformed primitive batch {group_number}")
        for number, (request, reply) in enumerate(zip(group["requests"], group["replies"], strict=True)):
            require(isinstance(request, dict) and isinstance(reply, dict) and set(reply) == set(request) | {"digest"},
                    f"{label}: primitive echo fields differ at {group_number}/{number}")
            require(all(reply[key] == value for key, value in request.items()),
                    f"{label}: primitive reply is not an exact echo at {group_number}/{number}")
            input_hex, digest = request.get("input"), reply.get("digest")
            require(isinstance(input_hex, str) and isinstance(digest, str),
                    f"{label}: primitive input/digest is not hexadecimal")
            try:
                message, actual = bytes.fromhex(input_hex), bytes.fromhex(digest)
            except ValueError as error:
                raise QualificationError(f"{label}: malformed primitive hexadecimal") from error
            require(len(actual) == 32 and input_hex == message.hex() and digest == actual.hex(),
                    f"{label}: primitive values are noncanonical")
            if "occurrence" in request:
                personalization = request.get("personalization")
                require(isinstance(personalization, str), f"{label}: BLAKE request lacks personalization")
                try:
                    person = bytes.fromhex(personalization)
                except ValueError as error:
                    raise QualificationError(f"{label}: malformed BLAKE personalization") from error
                require(len(person) == 16 and personalization == person.hex()
                        and blake2b(message, digest_size=32, person=person).digest() == actual,
                        f"{label}: BLAKE reply is not truthful")
            else:
                require(sha256(message).digest() == actual, f"{label}: SHA reply is not truthful")

def _assert_source_result(reference: Json, observed: Json, invocation: ContextInvocation, label: str) -> None:
    _assert_source_trace(reference, observed, invocation.request, invocation.reference_request,
                         invocation.header_rule, label)


def _assert_source_trace(reference: Json, observed: Json, request: Json, reference_request: Json,
                         header_rule: str, label: str) -> None:
    require(observed.get("request") == request and observed.get("provider") == "lean-staged"
            and observed.get("status") == "ok", f"{label}: probe did not accept the exact request")
    _strict_equal(observed.get("block"), reference["block"], f"{label}.block")
    for key in ("span", "headerSpan", "countSpan", "transactionRoot", "authorizationRoot", "legacyTailMutated", "duplicateTxids"):
        _strict_equal(observed.get(key), reference[key], f"{label}.{key}")
    expected_occurrences = [{key: row[key] for key in ("ordinal", "format", "span", "txid", "authorizationLeaf")}
                            for row in reference["occurrences"]]
    _strict_equal(observed.get("occurrences"), expected_occurrences, f"{label}.occurrences")
    _strict_equal(observed.get("combined"),
                  reference["combinedCommitment"] if header_rule == "history-and-authorization" else None,
                  f"{label}.combined")
    _strict_equal(observed.get("trace"), expected_trace(reference_request, reference), f"{label}.trace")
    _assert_trace(observed.get("trace"), label)


def _snapshot_state(frames: object, label: str) -> Json:
    require(isinstance(frames, list) and len(frames) >= 2 and isinstance(frames[0], dict)
            and isinstance(frames[-1], dict) and frames[0].get("outcome") == "snapshot_begin"
            and frames[-1].get("outcome") == "snapshot_end" and isinstance(frames[0].get("state"), dict),
            f"{label}: snapshot frames are incomplete")
    return frames[0]["state"]


def _assert_history_trace(trace: object, invocation: ContextInvocation, before_frames: list[Json],
                          next_frames: list[Json], label: str) -> None:
    require(isinstance(trace, list) and trace, f"{label}: history backend trace is absent")
    before_state = _snapshot_state(before_frames, f"{label}.before")
    next_state = _snapshot_state(next_frames, f"{label}.next")
    _strict_equal(_state_view(before_state, invocation.stage.manifest, f"{label} snapshot before"),
                  invocation.before, f"{label}.snapshot-before")
    require(invocation.after is not None, f"{label}: history trace lacks a successor")
    _strict_equal(_state_view(next_state, invocation.stage.manifest, f"{label} snapshot next"),
                  invocation.after, f"{label}.snapshot-next")
    before_history, next_history = before_state.get("history"), next_state.get("history")
    require(isinstance(before_history, dict) and isinstance(next_history, dict)
            and before_history.get("root") == invocation.before["historyRoot"]
            and next_history.get("root") == invocation.after["historyRoot"]
            and before_history.get("root") != next_history.get("root")
            and next_history.get("branchId") == invocation.branch,
            f"{label}: history trace is not a genuine parent-to-next transition")
    require(next_history["leafCount"] == (1 if invocation.history_reset else before_history["leafCount"] + 1),
            f"{label}: successor does not preserve the selected reset or append")
    histories = (before_history, next_history)
    completed = 0
    for number, round_ in enumerate(trace):
        require(isinstance(round_, dict) and set(round_) == {"format", "branchId", "request", "replies"}
                and type(round_.get("format")) is int and round_["format"] in {1, 2, 3}
                and isinstance(round_.get("request"), dict) and isinstance(round_.get("replies"), list),
                f"{label}: malformed history backend round {number}")
        request = round_["request"]
        require(completed < len(histories) and type(request.get("occurrence")) is int
                and request["occurrence"] == completed and request.get("job") == invocation.request["job"],
                f"{label}: history round is not from the selected job and ordered phase")
        history = histories[completed]
        branch = history["branchId"]
        require(round_["branchId"] == branch
                and request.get("personalization") == (b"ZcashHistory" + branch.to_bytes(4, "little")).hex(),
                f"{label}: history round uses the wrong epoch branch")
        _assert_trace([{"requests": [request], "replies": round_["replies"]}],
                      f"{label}.history-{number}")
        if request.get("stage") == "historyRoot":
            digest = round_["replies"][0]["digest"]
            require(request.get("index") == history["leafCount"]
                    and bytes.fromhex(digest)[::-1].hex() == history["root"],
                    f"{label}: history round did not construct the retained phase root")
            completed += 1
        else:
            require(request.get("stage") in ({"historyBag"} if completed == 0 else {"historyCarry", "historyBag"}),
                    f"{label}: wrong history stage for the current phase")
    require(completed == len(histories), f"{label}: did not construct both history roots")


def _assert_v6_projection(reference: Json, formats: tuple[str, ...],
                          components: tuple[tuple[int, int, int, int], ...], label: str) -> None:
    occurrences, transactions = reference.get("occurrences"), reference.get("block", {}).get("transactions")
    require(isinstance(occurrences, list) and isinstance(transactions, list)
            and len(occurrences) == len(transactions) and all(isinstance(row, dict) for row in occurrences)
            and tuple(row.get("format") for row in occurrences) == formats,
            f"{label}: retained source formats differ")
    v6 = [(ordinal, transaction) for ordinal, (occurrence, transaction) in
          enumerate(zip(occurrences, transactions, strict=True)) if occurrence["format"] == "v6"]
    require(len(v6) == len(components), f"{label}: V6 occurrence count differs")
    for (ordinal, transaction), (spends, outputs, orchard, ironwood) in zip(v6, components, strict=True):
        require(isinstance(transaction, dict) and transaction.get("version") == 6
                and transaction.get("overwintered") is True and type(transaction.get("consensusBranchId")) is int,
                f"{label}: V6 DTO {ordinal} is incomplete")
        _hex32(transaction.get("authDigest"), f"{label}: V6 DTO {ordinal} authorization digest")
        require(isinstance(transaction.get("saplingSpends"), list) and isinstance(transaction.get("saplingCommitments"), list)
                and (len(transaction["saplingSpends"]), len(transaction["saplingCommitments"])) == (spends, outputs),
                f"{label}: V6 DTO {ordinal} Sapling projection differs")
        for name, count in (("orchard", orchard), ("ironwood", ironwood)):
            bundle = transaction.get(name)
            require(name not in transaction if count == 0 else
                    isinstance(bundle, dict) and isinstance(bundle.get("actions"), list) and len(bundle["actions"]) == count,
                    f"{label}: V6 DTO {ordinal} {name} projection differs")


def _assert_context_identity(observed: Json, invocation: ContextInvocation, label: str) -> None:
    _strict_equal(observed.get("restored"), invocation.before, f"{label}.restored")
    _strict_equal(observed.get("effective"), invocation.effective, f"{label}.effective")
    _strict_equal(observed.get("before"), invocation.effective, f"{label}.before")
    source = invocation.original.get("source") if isinstance(invocation.original, dict) else None
    if source == "unchanged-original-with-foreign-parent":
        expected = {**invocation.before, "historyRoot": invocation.request["parentHistoryRoot"]}
        _strict_equal(invocation.effective, expected, f"{label}.foreign-substitution")
    if source == "unchanged-original-without-history":
        expected = {**invocation.before, "historyRoot": None, "historyBranch": None, "historyLeaves": None}
        _strict_equal(invocation.effective, expected, f"{label}.history-deletion")


def _verified_note_streams(block: Json, receipts: Iterable[Json], label: str) -> dict[str, list[Json]]:
    """Bind the native verifier's public cmx rows to the independent source projection."""
    pools = {11: "orchard", 15: "ironwood"}
    by_site = {}
    for receipt in receipts:
        job = receipt["job"]
        if job["kind"] not in pools:
            require("actionAuthorization" not in receipt, f"{label}: foreign verifier trace")
            continue
        site = (pools[job["kind"]], job["txIndex"])
        require(site not in by_site, f"{label}: duplicate verifier receipt at {site}")
        by_site[site] = receipt
    streams = {pool: [] for pool in pools.values()}
    for ordinal, tx in enumerate(block["transactions"]):
        for pool, stream in streams.items():
            if pool not in tx:
                continue
            site = (pool, ordinal)
            receipt = by_site.pop(site, None)
            require(receipt is not None, f"{label}: missing verifier receipt at {site}")
            bundle = tx[pool]
            verified = receipt.get("actionAuthorization")
            require(isinstance(verified, dict) and isinstance(verified.get("actions"), list),
                    f"{label}: missing verifier Action trace at {site}")
            for key, value in (("source", "zebra-halo2-item-input"), ("pool", pool), ("format", tx["version"])):
                _strict_equal(verified.get(key), value, f"{label}.{site}.{key}")
            for key, value in (("ok", True), ("code", "ok"), ("proofs", 1), ("bindingSignatures", 1),
                               ("spendSignatures", len(bundle["actions"]))):
                _strict_equal(receipt.get(key), value, f"{label}.{site}.{key}")
            source_cmx = [bytes.fromhex(action["commitment"])[::-1].hex() for action in bundle["actions"]]
            _strict_equal([row.get("ordinal") for row in verified["actions"]], list(range(len(source_cmx))),
                          f"{label}.{site}.action-ordinals")
            _strict_equal([row.get("cmx") for row in verified["actions"]], source_cmx, f"{label}.{site}.cmx")
            for index, (action, cmx) in enumerate(zip(verified["actions"], source_cmx, strict=True)):
                instance = action.get("instance")
                require(isinstance(instance, list) and len(instance) >= 7 and instance[6] == cmx,
                        f"{label}.{site}: instance cmx differs at slot {index}")
                stream.append({"transactionOrdinal": ordinal, "actionOrdinal": index, "cmxLE": cmx,
                               "revision": verified["revision"]})
    require(not by_site, f"{label}: surplus verifier receipts at {sorted(by_site)}")
    return streams


def _assert_note_installation(block: Json, receipts: Iterable[Json], before: Json, after: Json,
                              trace: list[Json], label: str) -> dict[str, list[Json]]:
    check_note_trace(trace, block, label, active="orchardRoot" in after)
    streams = _verified_note_streams(block, receipts, label)
    check_schedule(trace, before, after, streams, label)
    results = {}
    for row in trace:
        request = row["request"]
        key = (DEPTH - 1 - request["level"], read_node(bytes.fromhex(request["left"])),
               read_node(bytes.fromhex(request["right"])))
        reply = row["replies"][0]["result"]
        result = None if reply is None else read_node(bytes.fromhex(reply))
        require(results.setdefault(key, result) == result, f"{label}: inconsistent compression answers")

    def compress(layer, left, right):
        key = (layer, left, right)
        require(key in results, f"{label}: missing compression of an original source interval")
        return results[key]

    for pool, stream in streams.items():
        if pool + "Root" not in after:
            require(not stream, f"{label}: inactive {pool} received source commitments")
            continue
        def compact(state):
            if pool + "Root" not in state:
                return (0, "00", bytes.fromhex(EMPTY_VECTOR_LE[DEPTH])[::-1].hex())
            return (state[pool + "LeafCount"], state[pool + "Frontier"], state[pool + "Root"])
        count, frontier, root = compact(before)
        parent = PerfectTree((), compress, parent_frontier=bytes.fromhex(frontier)).observe()
        _strict_equal((parent.count, parent.frontier, parent.root), (count, frontier, root), f"{label}.{pool}.parent")
        leaves = [read_node(bytes.fromhex(row["cmxLE"])) for row in stream]
        tree = PerfectTree(leaves, compress, parent_frontier=bytes.fromhex(frontier)).observe()
        _strict_equal((tree.count, tree.frontier, tree.root), compact(after), f"{label}.{pool}.installed")
        for offset, row in enumerate(stream):
            row["position"] = count + offset
    return streams


def _assert_context_success(reference: Json, observed: Json, invocation: ContextInvocation, label: str) -> Json:
    _assert_source_result(reference, observed, invocation, label)
    _assert_context_identity(observed, invocation, label)
    scope = "completion" if invocation.finalize is not None else "header-component"
    require(observed.get("scope") == scope and observed.get("headerRule") == invocation.header_rule
            and observed.get("branch") == invocation.branch and observed.get("historyReset") is invocation.history_reset,
            f"{label}: selected policy is not the target phase")
    if scope == "completion":
        require(invocation.after is not None, f"{label}: completion invocation lacks expected next state")
        _strict_equal(observed.get("next"), invocation.after, f"{label}.next")
        before_frames = _snapshot_frames(invocation.stage, invocation.height - 1, f"{label} before")
        next_frames = _snapshot_frames(invocation.stage, invocation.height, f"{label} next")
        _strict_equal(observed.get("beforeSnapshot"), before_frames, f"{label}.before-snapshot")
        _strict_equal(observed.get("nextSnapshot"), next_frames, f"{label}.next-snapshot")
        require(isinstance(observed.get("historyTrace"), list), f"{label}: completion omitted the history backend trace")
        notes = _assert_note_installation(reference["block"], invocation.receipts, before_frames[0]["state"],
                                          next_frames[0]["state"], observed.get("noteTreeTrace"), label)
        if invocation.header_rule == "history-and-authorization":
            _assert_history_trace(observed["historyTrace"], invocation, before_frames, next_frames, label)
        return notes
    else:
        require("next" not in observed and all(field not in observed for field in
                ("historyTrace", "noteTreeTrace", "beforeSnapshot", "nextSnapshot")),
                f"{label}: header component returned retained state")
        return {}


def _assert_failed_completion(observed: Json, invocation: ContextInvocation, label: str,
                              *, before_height: int | None = None, history_trace: list[Json] | None = None,
                              note_trace: list[Json] | None = None) -> None:
    height = invocation.height - 1 if before_height is None else before_height
    before_frames = _snapshot_frames(invocation.stage, height, f"{label} before")
    require(observed.get("scope") == "completion" and "next" not in observed and "nextSnapshot" not in observed,
            f"{label}: failed completion installed successor state")
    _strict_equal(observed.get("beforeSnapshot"), before_frames, f"{label}.before-snapshot")
    _strict_equal(observed.get("historyTrace"), [] if history_trace is None else history_trace,
                  f"{label}.history-trace")
    if note_trace is not None:
        _strict_equal(observed.get("noteTreeTrace"), note_trace, f"{label}.note-tree-trace")


def _assert_component_refusal(observed: Json, invocation: ContextInvocation, *, kind: str, code: str, label: str,
                              require_header: bool = False) -> None:
    _strict_equal(observed.get("request"), invocation.request, f"{label}.request")
    require(observed.get("provider") == "lean-staged" and observed.get("status") == "refused"
            and observed.get("kind") == kind and observed.get("code") == code, f"{label}: wrong refusal")
    require(observed.get("scope") == "header-component" and "next" not in observed,
            f"{label}: component failure published a successor")
    require(all(field not in observed for field in ("historyTrace", "noteTreeTrace", "beforeSnapshot", "nextSnapshot")),
            f"{label}: refused component retained state")
    _assert_context_identity(observed, invocation, label)
    require(observed.get("headerRule") == invocation.header_rule and observed.get("branch") == invocation.branch
            and observed.get("historyReset") is invocation.history_reset,
            f"{label}: failed component selected the wrong policy")
    trace = expected_trace(invocation.reference_request)
    if not require_header and trace[-1]["requests"][0]["stage"] == "blockCommitment":
        trace = trace[:-1]
    _strict_equal(observed.get("trace"), trace, f"{label}.reached-exact-phase")
    if require_header:
        require(trace[-1]["requests"][0]["stage"] == "blockCommitment", f"{label}: did not reach the header component")


def _read_response(path: Path, label: str) -> Json:
    rows = _rows(path, label)
    require(len(rows) == 1, f"{label}: expected exactly one JSONL response")
    return rows[0]


def _probe(root: Path, output: Path, label: str, arguments: Any, invocation: ContextInvocation, commands: list[Json],
           artifacts: list[Json], *, finalize: Path | None, without_history: bool = False) -> Json:
    request_path = output / f"{label}.request.jsonl"
    _dump_lines(request_path, [invocation.request])
    argv = [str(Path(arguments.mixed_probe).resolve(strict=True)),
            str(Path(arguments.sha_backend).resolve(strict=True)),
            str(Path(arguments.blake_backend).resolve(strict=True)),
            str(invocation.prefix), str(invocation.received_at)]
    if without_history:
        require(finalize is None, f"{label}: missing-history call cannot finalize")
        argv.append("--without-history")
    elif finalize is not None:
        argv.extend((str(finalize), *note_tree_args(arguments.note_tree_backend)))
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=120, stdin=request_path)
    response = _read_response(Path(stdout), label)
    _strict_equal(response.get("request"), invocation.request, f"{label}.request")
    response_path = output / f"{label}.response.json"
    _dump(response_path, response)
    command = commands[-1]
    if finalize is not None:
        command["noteTreeBackend"] = identity(Path(argv[-1]), executable=True)
    command.update(id=label, invocation=invocation.identifier, height=invocation.height,
                   scope="completion" if finalize is not None else "header-component", executions=1,
                   expectedTrace=expected_trace(invocation.reference_request))
    artifacts.extend((identity(request_path), identity(response_path), command["stdout"], command["stderr"]))
    return response

def _assert_continuation_session(rows: list[Json],
                                 expected: tuple[str, str, str] | None = None, *,
                                 failure: tuple[str, str] = ("complete", "combined-receipt")) -> None:
    if expected is None:
        expected = (IDS["poison"], IDS["healthy"], IDS["followup"])
    require(len(rows) == len(expected) and tuple(row.get("request", {}).get("id") for row in rows) == expected,
            "continuation response IDs or order differ")
    poison, healthy, followup = rows
    require(poison.get("provider") == "lean-staged" and poison.get("status") == "refused"
            and (poison.get("kind"), poison.get("code")) == failure,
            f"continuation did not refuse at {failure[0]}/{failure[1]}")
    require(healthy.get("provider") == "lean-staged" and healthy.get("status") == "ok",
            "continuation healthy replacement was not accepted")
    require(followup.get("provider") == "lean-staged" and followup.get("status") == "ok",
            "continuation successor was not accepted")
    required = ((poison, ("initialRetained",)), (healthy, ("initialRetained", "installed")),
                (followup, ("consumedInstalled", "installed")))
    for row, fields in required:
        equality = row.get("stateEquality")
        require(isinstance(equality, dict) and equality.get("scheme") == "State.fields"
                and all(equality.get(field) is True for field in fields),
                "continuation lacks a complete retained-state comparison")


def _assert_reset_continuation_session(rows: list[Json],
                                       expected: tuple[str, str, str] | None = None) -> None:
    if expected is None:
        expected = (IDS["poison"], IDS["healthy"], IDS["followup"])
    require(len(rows) == len(expected) and tuple(row.get("request", {}).get("id") for row in rows) == expected,
            "reset continuation response IDs or order differ")
    poison, healthy, followup = rows
    require(poison.get("status") == "refused" and poison.get("kind") == "complete"
            and poison.get("code") == "combined-receipt" and healthy.get("status") == "ok",
            "reset control did not retain the poisoned/healthy prefix")
    require(followup.get("status") == "refused" and followup.get("kind") == "prepare"
            and followup.get("code") == "parent" and "next" not in followup,
            "reset control did not expose the original-parent mismatch")
    equality = followup.get("stateEquality")
    require(isinstance(equality, dict) and equality.get("scheme") == "State.fields"
            and equality.get("consumedInstalled") is False and equality.get("resetAfterHealthy") is True,
            "reset control did not prove the forced state reset")


def _assert_session_note_jobs(rows: list[Json], label: str) -> None:
    poison, healthy, following = rows
    active = "orchardRoot" in healthy["nextSnapshot"][0]["state"]
    jobs = [check_note_trace(row.get("noteTreeTrace"), healthy["block"], label, active=active)
            for row in (poison, healthy)]
    if following["status"] == "ok":
        jobs.append(check_note_trace(following.get("noteTreeTrace"), following["block"], label,
                                    active="orchardRoot" in following["nextSnapshot"][0]["state"]))
    else:
        _strict_equal(following.get("noteTreeTrace"), [], f"{label}.unprepared-followup")
    used = [job for job in jobs if job is not None]
    require(used == sorted(set(used)), f"{label}: reused or misordered note-tree jobs")


def _continuation(root: Path, output: Path, arguments: Any, mixed: ContextInvocation, poison: ContextInvocation,
                  healthy: ContextInvocation, followup: ContextInvocation, poisoned_finalize: Path,
                  commands: list[Json], artifacts: list[Json], label: str, reset_label: str,
                  *, reset_after_healthy: bool = False,
                  failure: tuple[str, str] = ("complete", "combined-receipt")) -> list[Json]:
    require(mixed.finalize is not None and followup.finalize is not None,
            "continuation lacks genuine source receipt boundaries")
    label = reset_label if reset_after_healthy else label
    request_path = output / f"{label}.request.jsonl"
    _dump_lines(request_path, (poison.request, healthy.request, followup.request))
    mode = "--continuation-reset-after-healthy" if reset_after_healthy else "--continuation"
    argv = [str(Path(arguments.mixed_probe).resolve(strict=True)),
            str(Path(arguments.sha_backend).resolve(strict=True)),
            str(Path(arguments.blake_backend).resolve(strict=True)),
            mode, str(mixed.prefix), str(mixed.received_at), str(poisoned_finalize),
            str(mixed.finalize), str(followup.received_at), str(followup.finalize),
            *note_tree_args(arguments.note_tree_backend)]
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=120, stdin=request_path)
    responses = _rows(Path(stdout), label)
    if reset_after_healthy:
        try:
            _assert_continuation_session(responses, (poison.identifier, healthy.identifier, followup.identifier))
        except QualificationError:
            pass
        else:
            raise QualificationError("reset control was accepted by the positive continuation comparator")
        _assert_reset_continuation_session(responses, (poison.identifier, healthy.identifier, followup.identifier))
    else:
        _assert_continuation_session(responses, (poison.identifier, healthy.identifier, followup.identifier),
                                     failure=failure)
    _assert_session_note_jobs(responses, label)
    def without_note_job(rows):
        return [({key: value for key, value in row["request"].items() if key != "job"},
                  row["replies"][0]["result"]) for row in rows]
    _strict_equal(without_note_job(responses[0]["noteTreeTrace"]),
                  without_note_job(responses[1]["noteTreeTrace"]),
                  f"{label}.failed-construction-matches-checked-retry")
    response_path = output / f"{label}.response.jsonl"
    _dump_lines(response_path, responses)
    command = commands[-1]
    command["noteTreeBackend"] = identity(Path(argv[-1]), executable=True)
    command.update(id=label, scope="retained-continuation-reset-control" if reset_after_healthy else "retained-continuation",
                   executions=3, requestIds=[poison.identifier, healthy.identifier, followup.identifier],
                   receiptBoundaries=[identity(poisoned_finalize), identity(mixed.finalize), identity(followup.finalize)],
                   expectedTrace=[expected_trace(poison.reference_request), expected_trace(healthy.reference_request),
                                  expected_trace(followup.reference_request)])
    artifacts.extend((identity(request_path), identity(response_path), command["stdout"], command["stderr"]))
    return responses


def _native(root: Path, output: Path, arguments: Any, invocation: ContextInvocation, reference: Json,
            commands: list[Json], artifacts: list[Json]) -> None:
    request = invocation.reference_request
    request_path = output / f"{invocation.identifier}.native.request.jsonl"
    _dump_lines(request_path, [request])
    label = invocation.identifier + "-zebra"
    _, stdout, _ = run_process(root, output, label, [str(Path(arguments.mixed_native).resolve(strict=True))],
                                commands, timeout=120, stdin=request_path)
    response = _read_response(Path(stdout), label)
    expected = {"request": request, "status": "ok", "block": reference["block"],
                "transactionRoot": reference["transactionRoot"], "authorizationRoot": reference["authorizationRoot"],
                "combined": reference["combinedCommitment"]}
    compare_native(expected, response)
    response_path = output / f"{label}.response.json"
    _dump(response_path, response)
    commands[-1].update(id=label, invocation=invocation.identifier, height=invocation.height,
                        scope="pinned-zebra-production", executions=1)
    artifacts.extend((identity(request_path), identity(response_path), commands[-1]["stdout"], commands[-1]["stderr"]))


def _invocation(stage: _Stage, output: Path, identifier: str, height: int, *, job: int,
                entry: Json | None = None) -> ContextInvocation:
    original = stage.index[height] if entry is None else entry
    raw = _raw(stage.corpus, original, identifier)
    before_state, after_state = stage.states[height - 1], stage.states[height]
    before, after = (_state_view(before_state, stage.manifest, f"{identifier} before"),
                     _state_view(after_state, stage.manifest, f"{identifier} after"))
    rule, branch, reset = _policy(stage.profile, height)
    prefix, finalize, received_at, receipts = _prefix(stage, output, identifier, height)
    request = _request(identifier, raw, job=job)
    reference_request = {**request, "parentHistoryRoot": before["historyRoot"]
                         if rule == "history-and-authorization" else None}
    return ContextInvocation(identifier, stage.lane, height, request, reference_request, prefix, received_at, finalize,
                             before, before, after, rule, branch, reset, original, receipts, stage)


def _all_pre_v5(stage: _Stage, output: Path, label: str, *, job: int) -> ContextInvocation:
    """Reframe the transparent H35 coinbase under V4 at the same actual parent.

    The deployed corpus uses V5 coinbases after activation. This explicitly
    component-only source retains the original transparent data and context;
    its changed header is never offered to PoW or native finalization.
    """
    height = 35
    donor = stage.index[height]
    raw = _raw(stage.corpus, donor, label)
    original = evaluate(_request(label, raw, job=job))
    occurrence, = original["occurrences"]
    require(occurrence["format"] == "v5", f"{label}: expected the selected original V5 coinbase")
    coinbase = parse_v5(raw, *occurrence["span"])
    require(len(coinbase.inputs) == 1 and len(coinbase.outputs) < 253 and
            not (coinbase.sapling_outputs or coinbase.sapling_spends or coinbase.orchard_actions),
            f"{label}: original is no longer a transparent coinbase")
    input_, = coinbase.inputs
    transparent = (b"\x01" + input_.outpoint + input_.script_sig_field + input_.sequence
                   + bytes([len(coinbase.outputs)]) + b"".join(row.wire for row in coinbase.outputs))
    transaction = bytes.fromhex("0400008085202f89") + transparent + coinbase.lock_time + coinbase.expiry_height + bytes(11)
    before = _state_view(stage.states[height - 1], stage.manifest, f"{label} before")
    rule, branch, reset = _policy(stage.profile, height)
    require(rule == "history-and-authorization" and before["historyRoot"] is not None, f"{label}: wrong parent policy")
    txid = sha256(sha256(transaction).digest()).digest()
    parent = bytes.fromhex(before["historyRoot"])[::-1]
    combined = blake2b(parent + b"\xff" * 32 + bytes(32), digest_size=32, person=b"ZcashBlockCommit").digest()
    changed = raw[:36] + txid + combined + raw[100:original["headerSpan"][1]] + b"\x01" + transaction
    prefix, _, received, _ = _prefix(stage, output, label, height, completion=False)
    request = _request(label, changed, job=job)
    ref = {**request, "parentHistoryRoot": before["historyRoot"]}
    return ContextInvocation(label, stage.lane, height, request, ref, prefix, received, None, before, before, None,
                             rule, branch, reset, {"construction": "transparent V4 at same parent", "donor": donor}, (), stage)


def _rooted_component(identifier: str, raw: bytes, parent: str, job: int) -> tuple[Json, Json]:
    result = evaluate(_request(identifier, raw, parent=parent, job=job))
    require(result["combinedCommitment"] is not None, f"{identifier}: modern component lacks a combination")
    roots = bytes.fromhex(result["transactionRoot"])[::-1] + bytes.fromhex(result["combinedCommitment"])[::-1]
    return _request(identifier, raw[:36] + roots + raw[100:], job=job), result

def _compact(source: bytes, at: int, label: str) -> tuple[int, int]:
    require(at < len(source), f"{label}: compact size is truncated")
    marker = source[at]
    widths = {253: 2, 254: 4, 255: 8}
    if marker < 253:
        return marker, at + 1
    width = widths[marker]
    require(at + 1 + width <= len(source), f"{label}: compact size body is truncated")
    value = int.from_bytes(source[at + 1:at + 1 + width], "little")
    minimum = {253: 253, 254: 1 << 16, 255: 1 << 32}[marker]
    require(value >= minimum, f"{label}: compact size is noncanonical")
    return value, at + 1 + width


def _transparent_end(source: bytes, at: int, limit: int, label: str) -> int:
    inputs, at = _compact(source, at, f"{label} inputs")
    for number in range(inputs):
        require(at + 36 <= limit, f"{label}: transparent input {number} is truncated")
        at += 36
        script, at = _compact(source, at, f"{label} input {number} script")
        require(at + script + 4 <= limit, f"{label}: transparent input {number} body is truncated")
        at += script + 4
    outputs, at = _compact(source, at, f"{label} outputs")
    for number in range(outputs):
        require(at + 8 <= limit, f"{label}: transparent output {number} is truncated")
        at += 8
        script, at = _compact(source, at, f"{label} output {number} script")
        require(at + script <= limit, f"{label}: transparent output {number} body is truncated")
        at += script
    return at


def _v5_orchard_offsets(source: bytes, transaction: Any, label: str) -> tuple[int, int]:
    require(not transaction.sapling_spends and not transaction.sapling_outputs and transaction.orchard_actions,
            f"{label}: expected an Orchard-only V5 transaction")
    at = _transparent_end(source, transaction.start + 20, transaction.stop, label)
    spends, at = _compact(source, at, f"{label} sapling spends")
    outputs, at = _compact(source, at, f"{label} sapling outputs")
    require(spends == outputs == 0, f"{label}: nonempty Sapling bundle was not independently excluded")
    actions, action_body = _compact(source, at, f"{label} orchard actions")
    require(actions == len(transaction.orchard_actions), f"{label}: Orchard action count disagrees with decoder")
    value_balance = action_body + 820 * actions + 1
    require(value_balance + 8 <= transaction.stop, f"{label}: Orchard value balance is truncated")
    return at, value_balance


def _component_variant(base: ContextInvocation, output: Path, identifier: str, raw: bytes, *, job: int,
                       construction: str) -> ContextInvocation:
    parent = base.before["historyRoot"]
    require(isinstance(parent, str), f"{identifier}: missing retained parent")
    request, reference = _rooted_component(identifier, raw, parent, job)
    prefix, _, received, _ = _prefix(base.stage, output, identifier, base.height, completion=False)
    return replace(base, identifier=identifier, request=request,
                   reference_request={**request, "parentHistoryRoot": parent}, prefix=prefix, received_at=received,
                   finalize=None, after=None, receipts=(),
                   original={"construction": construction, "donor": base.original, "repaired": reference})


def _v5_orchard_inflow(base: ContextInvocation, output: Path, identifier: str, *, job: int) -> ContextInvocation:
    raw = bytes.fromhex(base.request["sourceHex"])
    reference = evaluate(base.reference_request)
    occurrence = next(row for row in reference["occurrences"] if row["format"] == "v5")
    transaction = parse_v5(raw, *occurrence["span"])
    _, balance = _v5_orchard_offsets(raw, transaction, identifier)
    require(transaction.orchard_value_balance is not None
            and int.from_bytes(transaction.orchard_value_balance, "little", signed=True) >= 0,
            f"{identifier}: original V5 Orchard balance is not a permitted admission baseline")
    altered = bytearray(raw)
    altered[balance:balance + 8] = (-1).to_bytes(8, "little", signed=True)
    decoded = parse_v5(bytes(altered), *occurrence["span"])
    require(decoded.orchard_value_balance == (-1).to_bytes(8, "little", signed=True)
            and decoded.orchard_actions == transaction.orchard_actions,
            f"{identifier}: negative value balance did not preserve the exact V5 Orchard bundle")
    return _component_variant(base, output, identifier, bytes(altered), job=job,
                              construction="H422 original V5 Orchard bundle with only value balance made negative; "
                                           "transaction and combined header roots independently repaired")


def _v5_orchard_coinbase(base: ContextInvocation, output: Path, identifier: str, *, job: int) -> ContextInvocation:
    raw = bytes.fromhex(base.request["sourceHex"])
    reference = evaluate(base.reference_request)
    coinbase, ordinary = reference["occurrences"]
    require(coinbase["format"] == "v6" and ordinary["format"] == "v5", f"{identifier}: H422 formats changed")
    v5 = parse_v5(raw, *ordinary["span"])
    orchard_at, _ = _v5_orchard_offsets(raw, v5, identifier)
    coinbase_start, coinbase_stop = coinbase["span"]
    transparent_end = _transparent_end(raw, coinbase_start + 20, coinbase_stop, f"{identifier} V6 coinbase")
    require(raw[coinbase_start + 8:coinbase_start + 12] == raw[ordinary["span"][0] + 8:ordinary["span"][0] + 12],
            f"{identifier}: coinbase and original V5 branches differ")
    framed = (raw[ordinary["span"][0]:ordinary["span"][0] + 12] + raw[coinbase_start + 12:coinbase_start + 20]
              + raw[coinbase_start + 20:transparent_end] + b"\x00\x00" + raw[orchard_at:ordinary["span"][1]])
    decoded = parse_v5(framed)
    require(len(decoded.inputs) == 1 and decoded.inputs[0].outpoint == b"\x00" * 32 + b"\xff" * 4
            and decoded.orchard_actions and not decoded.sapling_spends and not decoded.sapling_outputs,
            f"{identifier}: reconstructed V5 coinbase does not preserve nonempty Orchard content")
    altered = raw[:coinbase_start] + framed + raw[coinbase_stop:]
    return _component_variant(base, output, identifier, altered, job=job,
                              construction="H422 V6 coinbase transparent section framed as V5 with the original "
                                           "nonempty V5 Orchard bundle; transaction and combined header roots independently repaired")


def _received_too_early(base: ContextInvocation, output: Path, identifier: str) -> ContextInvocation:
    reference = evaluate(base.reference_request)
    block_time = reference["block"]["time"]
    allowance = base.stage.profile["consensus"]["exceptions"]["localFutureSeconds"]
    require(type(block_time) is int and type(allowance) is int and block_time > allowance,
            f"{identifier}: retained time cannot form a local future-time witness")
    prefix, _, _, _ = _prefix(base.stage, output, identifier, base.height, completion=False)
    return replace(base, identifier=identifier, prefix=prefix, received_at=block_time - allowance - 1,
                   finalize=None, after=None, receipts=(),
                   request={**base.request, "id": identifier}, reference_request={**base.reference_request, "id": identifier},
                   original={"construction": "unchanged genuine H424 block and roots with receivedAt just before "
                                            "the active local-future limit", "donor": base.original})


def _v6_before_activation(original: ContextInvocation, output: Path, label: str, *, job: int) -> ContextInvocation:
    """Reframe the original transparent coinbase; this is a header component, not a mined block."""
    raw = bytes.fromhex(original.request["sourceHex"])
    coinbase_view = evaluate(original.reference_request)["occurrences"][0]
    require(coinbase_view["format"] == "v5", f"{label}: expected the selected original V5 coinbase")
    start, stop = coinbase_view["span"]
    coinbase = parse_v5(raw, start, stop)
    require(int.from_bytes(coinbase.branch, "little") == original.branch and len(coinbase.inputs) == 1
            and coinbase.outputs and not (coinbase.sapling_outputs or coinbase.sapling_spends or coinbase.orchard_actions),
            f"{label}: original is no longer a transparent coinbase on the selected branch")
    transaction = (V6_VERSION_WORD.to_bytes(4, "little") + V6_GROUP_ID.to_bytes(4, "little")
                   + raw[start + 8:stop] + b"\x00")  # Empty Ironwood after the existing empty Orchard.
    parent = original.reference_request["parentHistoryRoot"]
    request, result = _rooted_component(label, raw[:start] + transaction + raw[stop:], parent, job)
    require(result["occurrences"][0]["format"] == "v6",
            f"{label}: candidate does not isolate a framed V6 in the old era")
    prefix, _, received, _ = _prefix(original.stage, output, label, original.height, completion=False)
    return replace(original, identifier=label, request=request,
                   reference_request={**request, "parentHistoryRoot": parent}, prefix=prefix,
                   received_at=received, finalize=None, after=None, receipts=(),
                   original={"construction": "transparent V6 at original pre-activation parent", "donor": original.original})


def _control(stage: _Stage, output: Path, identifier: str, control_name: str, *, job: int,
             target: str, source_detail: str) -> ContextInvocation:
    control = stage.controls.get(control_name)
    require(isinstance(control, dict), f"{identifier}: retained control is absent")
    height, parent = control.get("parentHeight"), control.get("parentHash")
    require(type(height) is int and height + 1 in stage.index and parent == stage.index[height]["blockHash"],
            f"{identifier}: control parent is not an original contiguous parent")
    require(control.get("sourceStage") == "commit" and control.get("target") == target
            and control.get("sourceCode") == "zebra_rejected" and control.get("sourceDetail") == source_detail,
            f"{identifier}: the pinned source did not observe the selected rejection")
    raw = _raw(stage.corpus, control, identifier)
    target_height = height + 1
    before = _state_view(stage.states[height], stage.manifest, f"{identifier} before")
    after = (_state_view(stage.states[target_height], stage.manifest, f"{identifier} after")
             if target_height in stage.states else None)
    rule, branch, reset = _policy(stage.profile, target_height)
    prefix, _, received_at, _ = _prefix(stage, output, identifier, target_height, completion=False)
    request = _request(identifier, raw, job=job)
    reference_request = {**request, "parentHistoryRoot": before["historyRoot"]}
    return ContextInvocation(identifier, stage.lane, target_height, request, reference_request, prefix, received_at, None,
                             before, before, after, rule, branch, reset, control, (), stage)


def _v6_wrong_branch(invocation: ContextInvocation) -> ContextInvocation:
    """Keep the original typed-reader negative; repair only its header for the Lean component."""
    raw = bytes.fromhex(invocation.request["sourceHex"])
    parent = invocation.before["historyRoot"]
    request, expected = _rooted_component(invocation.identifier, raw, parent, invocation.request["job"])
    branches = [tx["consensusBranchId"] for item, tx in zip(
        expected["occurrences"], expected["block"]["transactions"], strict=True) if item["format"] == "v6"]
    require(branches == [invocation.branch, 0x5437F330],
            f"{invocation.identifier}: expected one later V6 with the pre-activation branch")
    require(request["sourceHex"] != raw.hex() and expected["transactionRoot"] != expected["block"]["merkleRoot"],
            f"{invocation.identifier}: native parser control no longer needs a repaired transaction root")
    return replace(invocation, request=request, reference_request={**request, "parentHistoryRoot": parent},
                   original={**invocation.original, "construction": "only header roots repaired, no PoW or receipts"})


def _nonzero_terminator(invocation: ContextInvocation, identifier: str) -> ContextInvocation:
    raw = bytes.fromhex(invocation.request["sourceHex"])
    reference = evaluate(invocation.reference_request)
    parent = bytes.fromhex(invocation.before["historyRoot"])[::-1]
    authorization = bytes.fromhex(reference["authorizationRoot"])[::-1]
    combined = blake2b(parent + authorization + b"\x01" + b"\0" * 31, digest_size=32,
                       person=b"ZcashBlockCommit").digest()
    require(raw[68:100] != combined, "nonzero terminator did not change the header")
    changed = raw[:68] + combined + raw[100:]
    request = _request(identifier, changed, job=invocation.request["job"] + 100)
    reference_request = {**request, "parentHistoryRoot": invocation.before["historyRoot"]}
    return ContextInvocation(identifier, invocation.lane, invocation.height, request, reference_request,
                             invocation.prefix, invocation.received_at, None, invocation.before, invocation.effective, None,
                             invocation.header_rule, invocation.branch, invocation.history_reset,
                             {"source": "same-original-with-nonzero-header-terminator"}, (), invocation.stage)


def _mutated_transaction_root(invocation: ContextInvocation, identifier: str) -> ContextInvocation:
    raw = bytearray(bytes.fromhex(invocation.request["sourceHex"]))
    raw[36] ^= 1
    request = _request(identifier, bytes(raw), job=invocation.request["job"] + 101)
    reference_request = {**request, "parentHistoryRoot": invocation.before["historyRoot"]}
    return ContextInvocation(identifier, invocation.lane, invocation.height, request, reference_request,
                             invocation.prefix, invocation.received_at, None, invocation.before, invocation.effective, None,
                             invocation.header_rule, invocation.branch, invocation.history_reset,
                             {"source": "same-original-with-mutated-header-transaction-root"}, (), invocation.stage)


def _foreign_parent(invocation: ContextInvocation, identifier: str, *, substitute: str | None = None) -> ContextInvocation:
    actual = invocation.before["historyRoot"]
    require(actual is not None, "foreign-parent control requires actual history")
    foreign = substitute if substitute is not None else ("00" * 32 if actual != "00" * 32 else "ff" * 32)
    require(_hex32(foreign, f"{identifier} foreign parent") != actual, "foreign-parent control did not change the parent")
    request = {**invocation.request, "id": identifier, "job": invocation.request["job"] + 102,
               "parentHistoryRoot": foreign}
    effective = {**invocation.before, "historyRoot": foreign}
    return ContextInvocation(identifier, invocation.lane, invocation.height, request, request,
                             invocation.prefix, invocation.received_at, None, invocation.before, effective, None,
                             invocation.header_rule, invocation.branch, invocation.history_reset,
                             {"source": "unchanged-original-with-foreign-parent"}, (), invocation.stage)


def _missing_parent(invocation: ContextInvocation, identifier: str) -> ContextInvocation:
    request = {**invocation.request, "id": identifier, "job": invocation.request["job"] + 103}
    effective = {**invocation.before, "historyRoot": None, "historyBranch": None, "historyLeaves": None}
    return ContextInvocation(identifier, invocation.lane, invocation.height, request,
                             {**request, "parentHistoryRoot": invocation.before["historyRoot"]}, invocation.prefix,
                             invocation.received_at, None, invocation.before, effective, None, invocation.header_rule,
                             invocation.branch, invocation.history_reset,
                             {"source": "unchanged-original-without-history"}, (), invocation.stage)


def _history_finalize(output: Path, invocation: ContextInvocation, identifier: str, *, field: str) -> Path:
    require(invocation.finalize is not None, f"{identifier}: native history mutation needs a genuine completion frame")
    final = _rows(invocation.finalize, f"{identifier} finalization")
    require(len(final) == 1 and isinstance(final[0].get("receipts"), list),
            f"{identifier}: finalization frame is malformed")
    mutated = deepcopy(final[0])
    candidates = [receipt for receipt in mutated["receipts"] if isinstance(receipt, dict)
                  and isinstance(receipt.get("job"), dict) and receipt["job"].get("kind") == 9
                  and isinstance(receipt.get("history"), dict)]
    require(len(candidates) == 1, f"{identifier}: expected one redundant native history receipt")
    history = candidates[0]["history"]
    if field == "branchId":
        value = history.get(field)
        require(type(value) is int, f"{identifier}: history branch is absent")
        history[field] = value ^ 1
    elif field == "root":
        value = history.get(field)
        _hex32(value, f"{identifier}: history root")
        history[field] = ("0" if value[0] != "0" else "1") + value[1:]
    else:
        raise ValueError(f"unsupported native history mutation: {field}")
    path = output / f"{identifier}.finalize.jsonl"
    _dump_lines(path, [mutated])
    return path


def _history_fault_wrapper(root: Path, output: Path, arguments: Any, identifier: str, *, fault: str,
                           job: int) -> tuple[Path, Path, Json]:
    provider = root / "tools/mixed_block_history_fault_provider.py"
    backend = Path(arguments.blake_backend).resolve(strict=True)
    require(provider.is_file(), f"{identifier}: history fault provider is missing")
    ledger = output / f"{identifier}.history-ledger.jsonl"
    wrapper = output / f"{identifier}.history-provider"
    wrapper.write_text("#!/bin/sh\nexec " + shlex.join(
        [sys.executable, "-B", str(provider.resolve()), str(backend), fault, str(job), str(ledger)]
    ) + ' "$@"\n', encoding="utf-8")
    wrapper.chmod(0o755)
    return wrapper, ledger, {"wrapper": identity(wrapper, executable=True), "script": identity(provider)}


def _history_fault_continuation(root: Path, output: Path, arguments: Any, identifier: str,
                                mixed: ContextInvocation, poison: ContextInvocation, healthy: ContextInvocation,
                                followup: ContextInvocation, wrapper: Path, commands: list[Json],
                                artifacts: list[Json]) -> list[Json]:
    require(mixed.finalize is not None and followup.finalize is not None, f"{identifier}: source boundaries missing")
    request_path = output / f"{identifier}.request.jsonl"
    _dump_lines(request_path, (poison.request, healthy.request, followup.request))
    argv = [str(Path(arguments.mixed_probe).resolve(strict=True)), str(Path(arguments.sha_backend).resolve(strict=True)),
            str(wrapper.resolve(strict=True)), "--continuation", str(mixed.prefix), str(mixed.received_at),
            str(mixed.finalize), str(mixed.finalize), str(followup.received_at), str(followup.finalize),
            *note_tree_args(arguments.note_tree_backend)]
    _, stdout, _ = run_process(root, output, identifier, argv, commands, timeout=120, stdin=request_path)
    rows = _rows(Path(stdout), identifier)
    require(len(rows) == 3 and tuple(row.get("request", {}).get("id") for row in rows) ==
            (poison.identifier, healthy.identifier, followup.identifier),
            f"{identifier}: live history session response order differs")
    _assert_session_note_jobs(rows, identifier)
    response_path = output / f"{identifier}.response.jsonl"
    _dump_lines(response_path, rows)
    command = commands[-1]
    command["noteTreeBackend"] = identity(Path(argv[-1]), executable=True)
    require(command["label"] == identifier, f"{identifier}: launch label drifted")
    command.update(id=identifier, scope="retained-history-stream", executions=3,
                   requestIds=[poison.identifier, healthy.identifier, followup.identifier],
                   expectedTrace=[expected_trace(item.reference_request) for item in (poison, healthy, followup)])
    artifacts.extend((identity(request_path), identity(response_path), command["stdout"], command["stderr"],
                      identity(wrapper, executable=True)))
    return rows


def _poison_finalize(output: Path, invocation: ContextInvocation, identifier: str) -> Path:
    require(invocation.finalize is not None, "receipt poison requires a genuine completion frame")
    final = _rows(invocation.finalize, f"{invocation.identifier} finalization")
    require(len(final) == 1 and final[0].get("command") == "finalize" and isinstance(final[0].get("receipts"), list),
            "receipt poison lacks one genuine finalize frame")
    poisoned = deepcopy(final[0])
    candidates = [receipt for receipt in poisoned["receipts"] if isinstance(receipt, dict)
                  and isinstance(receipt.get("job"), dict) and receipt["job"].get("kind") == 13
                  and isinstance(receipt.get("blockCommitment"), str)]
    require(len(candidates) == 1, "receipt poison lacks one native combined commitment receipt")
    value = candidates[0]["blockCommitment"]
    candidates[0]["blockCommitment"] = ("0" if value[0] != "0" else "1") + value[1:]
    path = output / f"{identifier}.finalize.jsonl"
    _dump_lines(path, [poisoned])
    return path


def note_preflight_sessions(root: Path, output: Path, arguments: Any, base: ContextInvocation,
                            commands: list[Json], artifacts: list[Json]) -> list[Json]:
    """Run supplied-parent preflight controls using the original H424/H425 boundaries."""
    require(base.height == 424 and base.finalize is not None, "preflight requires the original H424 completion")
    parent_frames = _snapshot_frames(base.stage, 423, "preflight original parent")
    cases = []
    for ordinal, (identifier, (pool, fault)) in enumerate(NOTE_PREFLIGHT_CASES.items()):
        job = 88_000 + ordinal * 3
        def retag(name: str, number: int) -> ContextInvocation:
            fields = {"id": name, "job": number}
            return replace(base, identifier=name, request={**base.request, **fields},
                           reference_request={**base.reference_request, **fields})
        poison = retag(identifier, job)
        healthy = retag(identifier + "-healthy", job + 1)
        following = _invocation(base.stage, output, identifier + "-successor", 425, job=job + 2)
        require(following.finalize is not None, f"{identifier}: missing successor receipts")
        expectations = [_record_expected(output, item) for item in (poison, healthy, following)]
        artifacts.extend(item["artifact"] for item in expectations)
        artifacts.extend((identity(following.prefix), identity(following.finalize)))
        request_path = output / f"{identifier}.request.jsonl"
        _dump_lines(request_path, (poison.request, healthy.request, following.request))
        argv = [str(Path(arguments.mixed_probe).resolve(strict=True)),
                str(Path(arguments.sha_backend).resolve(strict=True)),
                str(Path(arguments.blake_backend).resolve(strict=True)),
                f"--supplied-{pool}-{fault}", str(base.prefix), str(base.received_at),
                str(base.finalize), str(base.finalize), str(following.received_at),
                str(following.finalize), *note_tree_args(arguments.note_tree_backend)]
        _, stdout, _ = run_process(root, output, identifier, argv, commands, timeout=120, stdin=request_path)
        rows = _rows(Path(stdout), identifier)
        failure = ("note-tree", "parent-count") if fault == "large" else ("prepare", "historical-guard")
        _assert_continuation_session(rows, (poison.identifier, healthy.identifier, following.identifier), failure=failure)
        failed, retry, successor = rows
        _strict_equal(failed.get("request"), poison.request, f"{identifier}.request")
        _assert_context_identity(failed, poison, identifier)
        require(failed.get("scope") == "completion" and "next" not in failed and "nextSnapshot" not in failed,
                f"{identifier}: refusal installed a successor")
        supplied = deepcopy(parent_frames)
        state = supplied[0]["state"]
        count = state[pool + "LeafCount"]
        frontier = bytes.fromhex(state[pool + "Frontier"])
        decoded, _ = decode_frontier(frontier)
        require(type(count) is int and 0 < count < 2 ** DEPTH and decoded == count,
                f"{identifier}: original parent is not canonical and nonempty")
        state[pool + "LeafCount"] = 2 ** DEPTH
        if fault == "full":
            state[pool + "Frontier"] = encode_frontier(2 ** DEPTH, lambda _start, _width: 2, DEPTH).hex()
        _strict_equal(failed.get("beforeSnapshot"), supplied, f"{identifier}.supplied-parent")
        _strict_equal(failed.get("historyTrace"), [], f"{identifier}.history-trace")
        _strict_equal(failed.get("noteTreeTrace"), [], f"{identifier}.note-tree-trace")
        require(failed["stateEquality"].get("pureRawRefusal") is True
                and retry["stateEquality"].get("pureRawPrepared") is True,
                f"{identifier}: pure raw preflight and preparation differ")
        if fault == "large":
            detail = failed.get("completionDetail")
            require(isinstance(detail, str) and pool in detail.lower(), f"{identifier}: refusing pool differs")
        else:
            require(failed.get("completionDetail") == "amount", f"{identifier}: capacity guard differs")
        retry_sites = _assert_context_success(expectations[1]["reference"], retry, healthy, healthy.identifier)
        successor_sites = _assert_context_success(expectations[2]["reference"], successor, following, following.identifier)
        require(retry["noteTreeTrace"][0]["request"]["job"] < successor["noteTreeTrace"][0]["request"]["job"],
                f"{identifier}: successor did not allocate a new note-tree job")
        response_path = output / f"{identifier}.response.jsonl"
        _dump_lines(response_path, rows)
        command = commands[-1]
        command["noteTreeBackend"] = identity(Path(argv[-1]), executable=True)
        command.update(id=identifier, scope="supplied-note-preflight-continuation", executions=3,
                       requestIds=[poison.identifier, healthy.identifier, following.identifier],
                       receiptBoundaries=[identity(base.finalize), identity(following.finalize)],
                       expectedTrace=[item["trace"] for item in expectations])
        artifacts.extend((identity(request_path), identity(response_path), command["stdout"], command["stderr"]))
        cases.append({"id": identifier, "height": 424, "scope": "supplied-note-preflight-continuation",
                      "pool": pool, "fault": fault, "status": "passed", "kind": failure[0], "code": failure[1],
                      "requests": [poison.identifier, healthy.identifier, following.identifier],
                      "healthySites": retry_sites, "successorSites": successor_sites, "executions": 3})
    return cases


def contexts(root: Path, output: Path, arguments: Any) -> ContextEvidence:
    """Run retained genuine contexts and their component-scoped controls."""
    from integrity import read_contract
    from zpoon import toolchain_identities

    output.mkdir(parents=True, exist_ok=True)
    contract = read_contract(root / "requirements/current-contract.json")["digest"]
    source = source_closure(root)
    toolchains = toolchain_identities(native=True)
    nu5 = _open_stage(root, arguments, lane="configured-regtest-nu5", corpus_name="nu5",
                      observation=Path(arguments.nu5_observation), contract=contract, source=source,
                      toolchains=toolchains)
    nu6 = _open_stage(root, arguments, lane="configured-regtest-nu6", corpus_name="nu6",
                      observation=Path(arguments.nu6_observation), contract=contract, source=source,
                      toolchains=toolchains)
    nu63 = _open_stage(root, arguments, lane="configured-regtest-nu63", corpus_name="nu63",
                       observation=Path(arguments.nu63_observation), contract=contract, source=source,
                       toolchains=toolchains)
    nu7 = _open_stage(root, arguments, lane="configured-regtest-nu7", corpus_name="nu7",
                      observation=Path(arguments.nu7_observation), contract=contract, source=source,
                      toolchains=toolchains)

    nu5_activations = nu5.profile["consensus"]["activations"]
    nu6_activations = nu6.profile["consensus"]["activations"]
    nu63_activations = nu63.profile["consensus"]["activations"]
    nu7_activations = nu7.profile["consensus"]["activations"]
    require(nu5_activations.get("heartwood") == 8 and nu5_activations.get("canopy") == 30
            and nu5_activations.get("nu5") == 32, "configured-regtest-nu5 activation schedule differs")
    require(nu6_activations.get("nu6") == 280, "configured-regtest-nu6 activation schedule differs")
    require(nu63_activations.get("nu6_3") == 420 and nu7_activations.get("nu7") == 480,
            "configured-regtest V6 activation schedule differs")

    selected = [
        _invocation(nu5, output, IDS["heartwood"], 8, job=81_008),
        _invocation(nu5, output, IDS["canopy"], 30, job=81_030),
        _invocation(nu5, output, IDS["before"], 31, job=81_031),
        _invocation(nu5, output, IDS["at"], 32, job=81_032),
        _all_pre_v5(nu5, output, IDS["after"], job=81_035),
        _invocation(nu5, output, IDS["mixed"], 34, job=81_034),
        _invocation(nu6, output, IDS["nu6"], 280, job=82_280),
        _invocation(nu63, output, IDS["nu63_before"], 419, job=83_419),
        _invocation(nu63, output, IDS["nu63_activation"], 420, job=83_420),
        _invocation(nu63, output, IDS["nu63_mixed"], 422, job=83_422),
        _invocation(nu63, output, IDS["nu63_dual"], 424, job=83_424),
        _invocation(nu7, output, IDS["nu7_mixed"], 481, job=84_481),
    ]
    by_id = {item.identifier: item for item in selected}
    mixed = by_id[IDS["mixed"]]
    activation = by_id[IDS["nu63_activation"]]
    v6_context = by_id[IDS["nu63_dual"]]
    reference = evaluate(mixed.reference_request)
    formats = {row["format"] for row in reference["occurrences"]}
    require({"v4", "v5"} <= formats, "configured-regtest-nu5 H34 is not the required genuine V4/V5 mix")
    require(by_id[IDS["after"]].height > nu5_activations["nu5"], "post-NU5 all-pre-V5 witness is not post-NU5")
    for required, expected_rule in ((IDS["heartwood"], "activation-zero"), (IDS["canopy"], "parent-history"),
                                    (IDS["before"], "parent-history"), (IDS["at"], "history-and-authorization"),
                                    (IDS["mixed"], "history-and-authorization"),
                                    (IDS["nu6"], "history-and-authorization"),
                                    (IDS["nu63_before"], "history-and-authorization"),
                                    (IDS["nu63_activation"], "history-and-authorization"),
                                    (IDS["nu63_mixed"], "history-and-authorization"),
                                    (IDS["nu63_dual"], "history-and-authorization"),
                                    (IDS["nu7_mixed"], "history-and-authorization")):
        require(by_id[required].header_rule == expected_rule, f"{required}: selected wrong policy phase")
    require(by_id[IDS["at"]].history_reset and by_id[IDS["nu6"]].history_reset
            and by_id[IDS["nu63_activation"]].history_reset,
            "activation contexts do not select history reset")
    require(by_id[IDS["nu6"]].before["historyRoot"] != by_id[IDS["nu6"]].after["historyRoot"],
            "NU6 reset did not preserve the old parent distinctly from the new history")
    require(activation.branch == 0x37A5165B and by_id[IDS["nu7_mixed"]].branch == 0x77190AD9
            and activation.branch != by_id[IDS["nu7_mixed"]].branch,
            "V6 deployment branches were not distinguished")

    branch_control = _control(nu5, output, IDS["branch"], "nu5-wrong-branch-id", job=81_132,
                              target="nu5_branch_id",
                              source_detail="Block { source: WrongTransactionConsensusBranchId }")
    v5_branch_control = _control(nu63, output, IDS["v5_branch"], "nu63-v5-wrong-wire-branch", job=83_522,
                                 target="nu6_3_branch_id",
                                 source_detail="Block { source: WrongTransactionConsensusBranchId }")
    v6_branch_control = _v6_wrong_branch(_control(
        nu63, output, IDS["v6_branch"], "nu63-v6-wrong-wire-branch", job=83_524,
        target="nu6_3_branch_id",
        source_detail="deserializing raw block: io error: Orchard-protocol bundles may not be present in this "
                      "transaction version under the transaction's consensus branch ID"))
    early_v6 = _v6_before_activation(by_id[IDS["nu63_before"]], output, IDS["v6_before_activation"], job=83_519)
    nu7_v4_control = _control(nu7, output, IDS["nu7_v4_retirement"], "nu7-v4-post-activation", job=84_482,
                              target="transaction_version",
                              source_detail="Transaction(UnsupportedByNetworkUpgrade(4, Nu7))")
    version_controls = (branch_control, v5_branch_control, v6_branch_control, early_v6, nu7_v4_control)
    invocations = (*selected, *version_controls)
    commands: list[Json] = []
    cases: list[Json] = []
    artifacts: list[Json] = []
    expected: dict[str, Json] = {}
    selected_responses: dict[str, Json] = {}

    def bound_case(invocation: ContextInvocation, response: Json, *, kind: str | None = None,
                   code: str | None = None, provider: Json | None = None) -> Json:
        launch = commands[-1]
        require(launch.get("label") == invocation.identifier, f"{invocation.identifier}: launch label drifted")
        row = {"id": invocation.identifier, "height": invocation.height, "status": response["status"],
               "scope": response["scope"], "input": {"request": invocation.request,
               "sourceRawSha256": sha256(bytes.fromhex(invocation.request["sourceHex"])).hexdigest()},
               "launch": launch, "state": {key: response.get(key) for key in
                   ("restored", "effective", "before", "beforeSnapshot", "next", "nextSnapshot")},
               "trace": response.get("trace"), "historyTrace": response.get("historyTrace"),
               "noteTreeTrace": response.get("noteTreeTrace"),
               "executions": 1}
        if kind is not None:
            row.update(kind=kind, code=code)
        if provider is not None:
            row["historyProvider"] = provider
        return row
    for invocation in invocations:
        expected[invocation.identifier] = _record_expected(output, invocation)
        artifacts.extend((expected[invocation.identifier]["artifact"], identity(invocation.prefix)))
        if invocation.finalize is not None:
            artifacts.append(identity(invocation.finalize))
    for identifier, formats, components in (
        (IDS["nu63_activation"], ("v6",), ((0, 0, 0, 1),)),
        (IDS["nu63_mixed"], ("v6", "v5"), ((0, 0, 0, 0),)),
        (IDS["nu63_dual"], ("v6", "v6"), ((0, 0, 0, 0), (0, 0, 2, 1))),
        (IDS["nu7_mixed"], ("v6", "v5"), ((0, 0, 0, 0),)),
    ):
        _assert_v6_projection(expected[identifier]["reference"], formats, components, identifier)

    def assert_genuine_native_receipt(invocation: ContextInvocation) -> None:
        if invocation.finalize is None or invocation.header_rule != "history-and-authorization":
            return
        receipt = [row for row in invocation.receipts if isinstance(row, dict)
                   and isinstance(row.get("job"), dict) and row["job"].get("kind") == 13]
        history = receipt[0]["job"].get("history") if len(receipt) == 1 else None
        require(len(receipt) == 1 and isinstance(history, dict)
                and receipt[0].get("blockCommitment") == expected[invocation.identifier]["reference"]["combinedCommitment"]
                and history.get("root") == invocation.before["historyRoot"],
                f"{invocation.identifier}: genuine native combined receipt is not bound to the old parent")

    for invocation in selected:
        response = _probe(root, output, invocation.identifier, arguments, invocation, commands, artifacts,
                          finalize=invocation.finalize)
        sites = _assert_context_success(expected[invocation.identifier]["reference"], response, invocation,
                                        invocation.identifier)
        assert_genuine_native_receipt(invocation)
        selected_responses[invocation.identifier] = response
        cases.append({"id": invocation.identifier, "height": invocation.height,
                      "sourceRawSha256": sha256(bytes.fromhex(invocation.request["sourceHex"])).hexdigest(),
                      "status": "ok", "scope": response["scope"], "headerRule": invocation.header_rule,
                      "branch": invocation.branch, "historyReset": invocation.history_reset,
                      "noteActionSites": sites, "executions": 1})
    selected_sites = {row["id"]: row["noteActionSites"] for row in cases}
    for key, counts in (("mixed", (1, 0)), ("nu63_activation", (0, 1)), ("nu63_mixed", (2, 0)),
                        ("nu63_dual", (2, 1))):
        sites = selected_sites[IDS[key]]
        require(tuple(len(sites[pool]) for pool in ("orchard", "ironwood")) == counts,
                f"{IDS[key]}: missing required joined authorization/installation witness")
    cases.append({"id": IDS["echo"], "invocation": mixed.identifier, "height": mixed.height,
                  "scope": "decoded primitive exchanges", "status": "passed",
                  "kind": "transport", "code": "exact-echo-truthful", "executions": 1,
                  "expectedTrace": expected[mixed.identifier]["trace"]})

    for control in version_controls:
        response = _probe(root, output, control.identifier, arguments, control, commands, artifacts, finalize=None)
        _assert_component_refusal(response, control, kind="prepare", code="transaction-version",
                                  label=control.identifier)
        cases.append({"id": control.identifier, "height": control.height, "scope": "header-component",
                      "status": response["status"], "kind": "prepare", "code": "transaction-version",
                      "executions": 1})

    _native(root, output, arguments, mixed, expected[mixed.identifier]["reference"], commands, artifacts)
    next(row for row in cases if row["id"] == mixed.identifier).update(
        nativeScope="pinned-zebra-production", nativeExecutions=1)

    child_history = activation.after["historyRoot"] if activation.after is not None else None
    require(isinstance(child_history, str), "NU6.3 activation has no retained child history root")
    legacy_controls = (
        (_missing_parent(mixed, IDS["missing"]), "header", "missing-parent-history", True, False),
        (_foreign_parent(mixed, IDS["foreign"]), "header", "combined-commitment", False, True),
        (_mutated_transaction_root(mixed, IDS["transaction_root"]), "prepare", "transaction-root", False, False),
        (_nonzero_terminator(mixed, IDS["terminator"]), "header", "combined-commitment", False, True),
    )
    v6_controls = (
        (_foreign_parent(activation, IDS["v6_child_history"], substitute=child_history),
         "header", "combined-commitment", False, True),
        (_missing_parent(v6_context, IDS["v6_missing"]), "header", "missing-parent-history", True, False),
        (_foreign_parent(v6_context, IDS["v6_foreign"]), "header", "combined-commitment", False, True),
        (_mutated_transaction_root(v6_context, IDS["v6_transaction_root"]), "prepare", "transaction-root", False, False),
        (_nonzero_terminator(v6_context, IDS["v6_terminator"]), "header", "combined-commitment", False, True),
    )
    header_controls = tuple(control[0] for control in legacy_controls + v6_controls)
    for control, kind, code, without_history, require_header in legacy_controls + v6_controls:
        response = _probe(root, output, control.identifier, arguments, control, commands, artifacts,
                          finalize=None, without_history=without_history)
        _assert_component_refusal(response, control, kind=kind, code=code, label=control.identifier,
                                  require_header=require_header)
        cases.append({"id": control.identifier, "height": control.height, "scope": "header-component",
                      "status": response["status"], "kind": kind, "code": code, "executions": 1})

    received_early = _received_too_early(v6_context, output, IDS["received_early"])
    v5_inflow = _v5_orchard_inflow(by_id[IDS["nu63_mixed"]], output, IDS["v5_orchard_inflow"], job=83_710)
    v5_coinbase = _v5_orchard_coinbase(by_id[IDS["nu63_mixed"]], output, IDS["v5_orchard_coinbase"], job=83_711)
    admission_controls = ((received_early, "operational", "local-future"),
                          (v5_inflow, "prepare", "orchard-restricted"),
                          (v5_coinbase, "prepare", "coinbase"))
    for control, kind, code in admission_controls:
        expected[control.identifier] = _record_expected(output, control)
        artifacts.extend((expected[control.identifier]["artifact"], identity(control.prefix)))
        response = _probe(root, output, control.identifier, arguments, control, commands, artifacts, finalize=None)
        _assert_component_refusal(response, control, kind=kind, code=code, label=control.identifier)
        case = bound_case(control, response, kind=kind, code=code)
        if control.identifier in {IDS["v5_orchard_inflow"], IDS["v5_orchard_coinbase"]}:
            case["structuralAdmissionControl"] = "original-byte V5 Orchard admission"
        cases.append(case)

    poisoned_finalize = _poison_finalize(output, mixed, IDS["poison"])
    artifacts.append(identity(poisoned_finalize))
    poison = replace(mixed, identifier=IDS["poison"],
        request={**mixed.request, "id": IDS["poison"], "job": 81_200},
        reference_request={**mixed.reference_request, "id": IDS["poison"], "job": 81_200})
    healthy = replace(mixed, identifier=IDS["healthy"],
        request={**mixed.request, "id": IDS["healthy"], "job": 81_201},
        reference_request={**mixed.reference_request, "id": IDS["healthy"], "job": 81_201})
    followup = _invocation(nu5, output, IDS["followup"], 35, job=81_202)
    require(followup.before == mixed.after and followup.finalize is not None,
            "continuation H35 is not the genuine H34 successor")
    for invocation in (poison, healthy, followup):
        expected[invocation.identifier] = _record_expected(output, invocation)
        artifacts.append(expected[invocation.identifier]["artifact"])
    artifacts.extend((identity(followup.prefix), identity(followup.finalize)))
    poison_response, healthy_response, followup_response = _continuation(
        root, output, arguments, mixed, poison, healthy, followup, poisoned_finalize, commands, artifacts,
        IDS["continuation"], IDS["continuation_reset"])
    _assert_context_identity(poison_response, poison, IDS["poison"])
    _assert_failed_completion(poison_response, poison, IDS["poison"])
    _strict_equal(poison_response.get("trace"), expected[poison.identifier]["trace"], f"{IDS['poison']}.trace")
    _assert_trace(poison_response.get("trace"), IDS["poison"])
    _assert_context_success(expected[healthy.identifier]["reference"], healthy_response, healthy, IDS["healthy"])
    _assert_context_success(expected[followup.identifier]["reference"], followup_response, followup, IDS["followup"])
    _strict_equal(poison_response.get("beforeSnapshot"), healthy_response.get("beforeSnapshot"),
                  f"{IDS['poison']}.healthy-before-snapshot")
    reset_poison, reset_healthy, reset_followup = _continuation(
        root, output, arguments, mixed, poison, healthy, followup, poisoned_finalize, commands, artifacts,
        IDS["continuation"], IDS["continuation_reset"], reset_after_healthy=True)
    _assert_context_identity(reset_poison, poison, IDS["continuation_reset"])
    _assert_context_success(expected[healthy.identifier]["reference"], reset_healthy, healthy,
                            IDS["continuation_reset"] + ".healthy")
    _strict_equal(reset_followup.get("request"), followup.request, f"{IDS['continuation_reset']}.request")
    require(reset_followup.get("provider") == "lean-staged" and reset_followup.get("status") == "refused"
            and reset_followup.get("kind") == "prepare" and reset_followup.get("code") == "parent",
            "reset control did not expose a failed H35 parent check")
    _assert_failed_completion(reset_followup, followup, IDS["continuation_reset"],
                              before_height=mixed.height - 1, note_trace=[])
    for field in ("restored", "effective", "before"):
        _strict_equal(reset_followup.get(field), mixed.before, f"{IDS['continuation_reset']}.{field}")
    reset_trace = expected[followup.identifier]["trace"]
    if reset_trace[-1]["requests"][0]["stage"] == "blockCommitment":
        reset_trace = reset_trace[:-1]
    _strict_equal(reset_followup.get("trace"), reset_trace, f"{IDS['continuation_reset']}.trace")
    _assert_trace(reset_followup.get("trace"), IDS["continuation_reset"])
    cases.extend((
        {"id": IDS["poison"], "height": mixed.height, "scope": "completion", "status": poison_response["status"],
         "kind": "complete", "code": "combined-receipt", "followup": IDS["healthy"], "executions": 1},
        {"id": IDS["healthy"], "height": mixed.height, "scope": "completion", "status": healthy_response["status"],
         "next": healthy_response["next"], "followup": IDS["followup"], "executions": 1},
        {"id": IDS["followup"], "height": followup.height, "scope": "completion", "status": followup_response["status"],
         "next": followup_response["next"], "executions": 1},
        {"id": IDS["continuation"], "scope": "retained-continuation", "status": "passed",
         "requests": [poison.identifier, healthy.identifier, followup.identifier], "executions": 3},
        {"id": IDS["continuation_reset"], "scope": "retained-continuation-reset-control",
         "status": reset_followup["status"], "kind": "prepare", "code": "parent",
         "requests": [poison.identifier, healthy.identifier, followup.identifier], "executions": 3},
    ))

    v6_poisoned_finalize = _poison_finalize(output, v6_context, IDS["v6_poison"])
    artifacts.append(identity(v6_poisoned_finalize))
    v6_poison = replace(v6_context, identifier=IDS["v6_poison"],
        request={**v6_context.request, "id": IDS["v6_poison"], "job": 83_600},
        reference_request={**v6_context.reference_request, "id": IDS["v6_poison"], "job": 83_600})
    v6_healthy = replace(v6_context, identifier=IDS["v6_healthy"],
        request={**v6_context.request, "id": IDS["v6_healthy"], "job": 83_601},
        reference_request={**v6_context.reference_request, "id": IDS["v6_healthy"], "job": 83_601})
    v6_followup = _invocation(nu63, output, IDS["v6_followup"], 425, job=83_602)
    require(v6_followup.before == v6_context.after and v6_followup.finalize is not None,
            "V6 continuation H425 is not the genuine H424 successor")
    for invocation in (v6_poison, v6_healthy, v6_followup):
        expected[invocation.identifier] = _record_expected(output, invocation)
        artifacts.append(expected[invocation.identifier]["artifact"])
    artifacts.extend((identity(v6_followup.prefix), identity(v6_followup.finalize)))
    _assert_v6_projection(expected[v6_followup.identifier]["reference"], ("v6", "v6"),
                          ((0, 0, 0, 0), (0, 2, 0, 0)), v6_followup.identifier)
    v6_poison_response, v6_healthy_response, v6_followup_response = _continuation(
        root, output, arguments, v6_context, v6_poison, v6_healthy, v6_followup, v6_poisoned_finalize,
        commands, artifacts, IDS["v6_continuation"], IDS["v6_continuation_reset"])
    v6_continuation_launch = commands[-1]
    _assert_context_identity(v6_poison_response, v6_poison, IDS["v6_poison"])
    _assert_failed_completion(v6_poison_response, v6_poison, IDS["v6_poison"])
    _strict_equal(v6_poison_response.get("trace"), expected[v6_poison.identifier]["trace"],
                  f"{IDS['v6_poison']}.trace")
    _assert_trace(v6_poison_response.get("trace"), IDS["v6_poison"])
    _assert_context_success(expected[v6_healthy.identifier]["reference"], v6_healthy_response,
                            v6_healthy, IDS["v6_healthy"])
    _assert_context_success(expected[v6_followup.identifier]["reference"], v6_followup_response,
                            v6_followup, IDS["v6_followup"])
    _strict_equal(v6_poison_response.get("beforeSnapshot"), v6_healthy_response.get("beforeSnapshot"),
                  f"{IDS['v6_poison']}.healthy-before-snapshot")
    assert_genuine_native_receipt(v6_followup)
    v6_reset_poison, v6_reset_healthy, v6_reset_followup = _continuation(
        root, output, arguments, v6_context, v6_poison, v6_healthy, v6_followup, v6_poisoned_finalize,
        commands, artifacts, IDS["v6_continuation"], IDS["v6_continuation_reset"], reset_after_healthy=True)
    _assert_context_identity(v6_reset_poison, v6_poison, IDS["v6_continuation_reset"])
    _assert_context_success(expected[v6_healthy.identifier]["reference"], v6_reset_healthy,
                            v6_healthy, IDS["v6_continuation_reset"] + ".healthy")
    _strict_equal(v6_reset_followup.get("request"), v6_followup.request,
                  f"{IDS['v6_continuation_reset']}.request")
    require(v6_reset_followup.get("provider") == "lean-staged" and v6_reset_followup.get("status") == "refused"
            and v6_reset_followup.get("kind") == "prepare" and v6_reset_followup.get("code") == "parent",
            "V6 reset control did not expose the original-parent mismatch")
    _assert_failed_completion(v6_reset_followup, v6_followup, IDS["v6_continuation_reset"],
                              before_height=v6_context.height - 1, note_trace=[])
    for field in ("restored", "effective", "before"):
        _strict_equal(v6_reset_followup.get(field), v6_context.before,
                      f"{IDS['v6_continuation_reset']}.{field}")
    v6_reset_trace = expected[v6_followup.identifier]["trace"]
    if v6_reset_trace[-1]["requests"][0]["stage"] == "blockCommitment":
        v6_reset_trace = v6_reset_trace[:-1]
    _strict_equal(v6_reset_followup.get("trace"), v6_reset_trace, f"{IDS['v6_continuation_reset']}.trace")
    _assert_trace(v6_reset_followup.get("trace"), IDS["v6_continuation_reset"])
    cases.extend((
        {"id": IDS["v6_poison"], "height": v6_context.height, "scope": "completion",
         "status": v6_poison_response["status"], "kind": "complete", "code": "combined-receipt",
         "followup": IDS["v6_healthy"], "executions": 1},
        {"id": IDS["v6_healthy"], "height": v6_context.height, "scope": "completion",
         "status": v6_healthy_response["status"], "next": v6_healthy_response["next"],
         "followup": IDS["v6_followup"], "executions": 1},
        {"id": IDS["v6_followup"], "height": v6_followup.height, "scope": "completion",
         "status": v6_followup_response["status"], "next": v6_followup_response["next"], "executions": 1},
        {"id": IDS["v6_continuation"], "scope": "retained-continuation", "status": "passed",
         "requests": [v6_poison.identifier, v6_healthy.identifier, v6_followup.identifier], "executions": 3},
        {"id": IDS["v6_continuation_reset"], "scope": "retained-continuation-reset-control",
         "status": v6_reset_followup["status"], "kind": "prepare", "code": "parent",
         "requests": [v6_poison.identifier, v6_healthy.identifier, v6_followup.identifier], "executions": 3},
    ))

    note_continuations = []
    for identifier, (height, field) in NOTE_COMPARISON_CONTROLS.items():
        base = {420: activation, 424: v6_context}[height]
        def retag(name, job):
            key = {"id": name, "job": job}
            return replace(base, identifier=name, request={**base.request, **key},
                           reference_request={**base.reference_request, **key})
        broken = retag(identifier, 85_000 + height)
        replacement = retag(identifier + "-healthy", 86_000 + height)
        following = _invocation(nu63, output, identifier + "-successor", height + 1, job=87_000 + height)
        broken_expected, replacement_expected, successor_expected = (
            _record_expected(output, invocation) for invocation in (broken, replacement, following))
        require(base.finalize is not None and following.finalize is not None, f"{identifier}: missing original receipts")
        poison_frame = _strict_load(base.finalize.read_text(encoding="utf-8"), f"{identifier}.original-receipts")
        [append] = [row for row in poison_frame["receipts"] if row["job"]["kind"] == 16]
        original = append[field]
        raw = bytes.fromhex(original)
        if field == "ironwoodFrontier":
            # Keep the canonical occupied geometry, count and claimed root.
            count, _ = decode_frontier(raw)
            require(len(raw) >= 41 and count > 1, f"{identifier}: missing canonical multi-leaf frontier")
            node = bytes(32) if any(raw[9:41]) else b"\x01" + bytes(31)
            altered = raw[:9] + node + raw[41:]
            require(decode_frontier(altered)[0] == count, f"{identifier}: frontier fault changed count")
        else:
            altered = bytes(32) if any(raw) else b"\x01" + bytes(31)
        append[field] = altered.hex()
        poison_path = output / f"{identifier}.finalize.jsonl"
        _dump_lines(poison_path, [poison_frame])
        failed, retry, successor = _continuation(root, output, arguments, base, broken, replacement, following,
                                                 poison_path, commands, artifacts, identifier, "",
                                                 failure=("note-tree", "receipt-disagreement"))
        _assert_context_identity(failed, broken, identifier)
        _assert_failed_completion(failed, broken, identifier)
        _strict_equal(failed.get("completionDetail"), {"pool": "ironwood"}, f"{identifier}.refusing-pool")
        _strict_equal(failed.get("trace"), broken_expected["trace"], f"{identifier}.header-trace")
        _assert_trace(failed.get("trace"), identifier)
        def without_job(rounds):
            return [({k: v for k, v in row["request"].items() if k != "job"}, row["replies"][0]["result"])
                    for row in rounds]
        _strict_equal(without_job(failed["noteTreeTrace"]), without_job(retry["noteTreeTrace"]),
                      f"{identifier}.completed-construction-before-refusal")
        retry_sites = _assert_context_success(replacement_expected["reference"], retry,
                                             replacement, replacement.identifier)
        successor_sites = _assert_context_success(successor_expected["reference"], successor, following, following.identifier)
        artifacts.extend((identity(poison_path), identity(following.finalize),
                          broken_expected["artifact"], replacement_expected["artifact"], successor_expected["artifact"]))
        cases.append({"id": identifier, "height": height, "scope": "retained-note-tree-continuation",
                      "faultField": field, "requests": [broken.identifier, replacement.identifier, following.identifier],
                      "status": "passed", "refusal": failed["code"], "healthySites": retry_sites,
                      "successorSites": successor_sites, "executions": 3})
        note_continuations.extend((broken, replacement, following))

    native_shape = replace(v6_context, identifier=IDS["history_native_shape"],
        request={**v6_context.request, "id": IDS["history_native_shape"]},
        reference_request={**v6_context.reference_request, "id": IDS["history_native_shape"]},
        finalize=_history_finalize(output, v6_context, IDS["history_native_shape"], field="branchId"))
    native_disagreement = replace(v6_context, identifier=IDS["history_disagreement"],
        request={**v6_context.request, "id": IDS["history_disagreement"]},
        reference_request={**v6_context.reference_request, "id": IDS["history_disagreement"]},
        finalize=_history_finalize(output, v6_context, IDS["history_disagreement"], field="root"))
    for control, code, history in ((native_shape, "native-history-shape", []),
                                   (native_disagreement, "receipt-disagreement",
                                    selected_responses[IDS["nu63_dual"]]["historyTrace"])):
        expected[control.identifier] = _record_expected(output, control)
        artifacts.extend((expected[control.identifier]["artifact"], identity(control.finalize)))
        response = _probe(root, output, control.identifier, arguments, control, commands, artifacts,
                          finalize=control.finalize)
        require(response.get("status") == "refused" and response.get("kind") == "history"
                and response.get("code") == code, f"{control.identifier}: wrong native history refusal")
        _assert_context_identity(response, control, control.identifier)
        _strict_equal(response.get("trace"), expected[control.identifier]["trace"], f"{control.identifier}.trace")
        _assert_trace(response.get("trace"), control.identifier)
        _assert_failed_completion(response, control, control.identifier, history_trace=history,
                                  note_trace=selected_responses[IDS["nu63_dual"]]["noteTreeTrace"])
        cases.append(bound_case(control, response, kind="history", code=code))

    def run_history_fault(identifier: str, fault: str, code: str, job: int) -> None:
        poison = replace(v6_context, identifier=identifier,
            request={**v6_context.request, "id": identifier, "job": job},
            reference_request={**v6_context.reference_request, "id": identifier, "job": job})
        healthy = replace(v6_context, identifier=identifier + "-healthy",
            request={**v6_context.request, "id": identifier + "-healthy", "job": job + 1},
            reference_request={**v6_context.reference_request, "id": identifier + "-healthy", "job": job + 1})
        followup = _invocation(nu63, output, identifier + "-followup", 425, job=job + 2)
        for invocation in (poison, healthy, followup):
            expected[invocation.identifier] = _record_expected(output, invocation)
            artifacts.append(expected[invocation.identifier]["artifact"])
        artifacts.extend((identity(followup.prefix), identity(followup.finalize)))
        wrapper, ledger, provider = _history_fault_wrapper(root, output, arguments, identifier, fault=fault, job=job)
        poison_response, healthy_response, followup_response = _history_fault_continuation(
            root, output, arguments, identifier, v6_context, poison, healthy, followup, wrapper, commands, artifacts)
        require(poison_response.get("status") == "refused" and poison_response.get("kind") in {"association", "history"}
                and poison_response.get("code") == code, f"{identifier}: wrong live stream refusal")
        _assert_context_identity(poison_response, poison, identifier)
        _strict_equal(poison_response.get("trace"), expected[poison.identifier]["trace"], f"{identifier}.trace")
        _assert_trace(poison_response.get("trace"), identifier)
        _assert_context_success(expected[healthy.identifier]["reference"], healthy_response, healthy, identifier + ".healthy")
        _assert_context_success(expected[followup.identifier]["reference"], followup_response, followup,
                                identifier + ".followup")
        equality = (poison_response.get("stateEquality"), healthy_response.get("stateEquality"),
                    followup_response.get("stateEquality"))
        require(all(isinstance(row, dict) and row.get("scheme") == "State.fields" for row in equality)
                and equality[0].get("initialRetained") is True
                and equality[1].get("initialRetained") is True and equality[1].get("installed") is True
                and equality[2].get("consumedInstalled") is True and equality[2].get("installed") is True,
                f"{identifier}: rejected stream did not retain and recover complete state")
        ledger_rows = _rows(ledger, f"{identifier} provider ledger")
        fault_rows = [row for row in ledger_rows if row.get("event") == "fault"]
        require(len(fault_rows) == 1 and fault_rows[0].get("fault") == fault,
                f"{identifier}: provider did not fault exactly once")
        fault_row = fault_rows[0]
        history = poison_response.get("historyTrace")
        require(isinstance(history, list), f"{identifier}: missing failed history trace")
        if fault == "foreign":
            require(len(history) == 1 and history[0].get("request") == fault_row["request"]
                    and fault_row["request"].get("occurrence") == 0
                    and history[0].get("replies") == fault_row["invalid"]
                    and fault_row.get("queued") is not None,
                    f"{identifier}: parent fault did not stop at the exact foreign echo")
        else:
            baseline_parent = []
            for round_ in selected_responses[IDS["nu63_dual"]]["historyTrace"]:
                if round_["request"]["occurrence"] != 0:
                    break
                rebound = deepcopy(round_)
                rebound["request"]["job"] = job
                for reply in rebound["replies"]:
                    reply["job"] = job
                baseline_parent.append(rebound)
            _strict_equal(history, baseline_parent, f"{identifier}.retained-parent-history")
            require(fault_row["request"].get("occurrence") == 1
                    and ((fault == "eof" and fault_row.get("invalid") is None)
                         or (fault == "malformed" and fault_row.get("invalid") == "not-json"
                             and fault_row.get("queued") is not None)),
                    f"{identifier}: next fault did not preserve the exact parent phase")
            for number, round_ in enumerate(history):
                _assert_trace([{"requests": [round_["request"]], "replies": round_["replies"]}],
                              f"{identifier}.history-{number}")
        starts = [row for row in ledger_rows if row.get("event") == "start"]
        require(len(starts) == 2 and starts[0].get("pid") != starts[1].get("pid"),
                f"{identifier}: failed history stream was not retired before healthy replacement")
        provider["ledger"] = identity(ledger)
        commands[-1]["historyProvider"] = provider
        artifacts.append(provider["ledger"])
        case = bound_case(poison, poison_response, kind=poison_response["kind"], code=code, provider=provider)
        case["recovery"] = {
            "healthy": {"request": healthy.request, "state": {key: healthy_response.get(key) for key in
                        ("beforeSnapshot", "next", "nextSnapshot")}, "trace": healthy_response.get("trace"),
                        "historyTrace": healthy_response.get("historyTrace"),
                        "noteTreeTrace": healthy_response.get("noteTreeTrace")},
            "followup": {"request": followup.request, "state": {key: followup_response.get(key) for key in
                         ("beforeSnapshot", "next", "nextSnapshot")}, "trace": followup_response.get("trace"),
                         "historyTrace": followup_response.get("historyTrace"),
                         "noteTreeTrace": followup_response.get("noteTreeTrace")},
            "providerLedger": provider["ledger"],
        }
        cases.append(case)

    run_history_fault(IDS["history_parent_foreign"], "foreign", "blake-echo", 83_720)
    run_history_fault(IDS["history_next_malformed"], "malformed", "primitive-transport", 83_730)
    run_history_fault(IDS["history_next_eof"], "eof", "primitive-transport", 83_740)
    cases.extend(note_preflight_sessions(root, output, arguments, v6_context, commands, artifacts))


    for invocation in (by_id[IDS["nu63_activation"]], by_id[IDS["nu63_mixed"]], v6_context,
                       by_id[IDS["nu7_mixed"]], v6_followup):
        _native(root, output, arguments, invocation, expected[invocation.identifier]["reference"], commands, artifacts)
        next(row for row in cases if row["id"] == invocation.identifier).update(
            nativeScope="pinned-zebra-production", nativeExecutions=1)
    from shielded_history_evidence import CASES as SHIELDED_CASES, FAMILY as SHIELDED_FAMILY, evidence as shielded_evidence
    shielded_cases, shielded_artifacts = shielded_evidence(
        root, output, arguments, {"nu63": nu63, "nu7": nu7}, v6_continuation_launch)
    cases.extend(shielded_cases)
    artifacts.extend(shielded_artifacts)
    import checked_shielded_history as checked
    import shielded_history_adequacy as adequacy
    checked_cases, checked_artifacts = checked.run(root, output / "checked-shielded-history", arguments, nu7, commands)
    adequacy_families, adequacy_cases, adequacy_artifacts = adequacy.run(root, output / "shielded-history-adequacy")
    require(len(adequacy_cases) == len(adequacy.IDS) and {row["id"] for row in adequacy_cases} == set(adequacy.IDS)
            and adequacy_families == {adequacy.FAMILY: len(adequacy.IDS)},
            "shielded history adequacy omitted, repeated, or substituted a required case or family")
    cases.extend((*checked_cases, *adequacy_cases))
    artifacts.extend((*checked_artifacts, *adequacy_artifacts))


    all_invocations = (*invocations, *header_controls, *(item[0] for item in admission_controls),
                       poison, healthy, followup, v6_poison, v6_healthy, v6_followup, native_shape, native_disagreement,
                       *note_continuations)
    for stage in (nu5, nu6, nu63, nu7):
        require(fresh_pass(stage.observation, contract=contract, source=source, toolchains=toolchains),
                f"{stage.lane}: fresh source/profile/toolchain binding changed during contextual check")
        for height in {item.height for item in all_invocations if item.stage is stage}:
            _raw(stage.corpus, stage.index[height], f"{stage.lane} H{height} recheck")
    _raw(nu5.corpus, branch_control.original, f"{branch_control.identifier} raw recheck")
    _raw(nu63.corpus, v5_branch_control.original, f"{v5_branch_control.identifier} raw recheck")
    _raw(nu63.corpus, v6_branch_control.original, f"{v6_branch_control.identifier} raw recheck")
    _raw(nu7.corpus, nu7_v4_control.original, f"{nu7_v4_control.identifier} raw recheck")
    require(len({item.identifier for item in all_invocations}) == len(all_invocations),
            "context invocation identity collision")
    required_cases = (set(IDS.values()) | set(NOTE_COMPARISON_CONTROLS) | NOTE_PREFLIGHT_CASES.keys()
                      | SHIELDED_CASES.keys() | checked.CASE_IDS | set(adequacy.IDS))
    require(len(cases) == len({row["id"] for row in cases}) and {row["id"] for row in cases} == required_cases,
            "contextual evidence omitted, duplicated, or substituted a required case")
    families = {
        "mixed-block-policy": len(selected),
        "mixed-block-admission": 1,
        "mixed-block-zebra": 1,
        "mixed-block-v6-context": 5,
        "mixed-block-v6-zebra": 5,
        "mixed-block-v6-controls": 9,
        "mixed-block-continuation": 1,
        "mixed-block-continuation-reset-control": 1,
        "mixed-block-v6-continuation": 1,
        "mixed-block-v6-continuation-reset-control": 1,
        "mixed-block-received-at": 1,
        "mixed-block-history-receipts": 2,
        "mixed-block-history-stream-recovery": 3,
        "mixed-block-verified-note-installation": sum(
            bool(sites) and any(sites.values()) for sites in selected_sites.values()),
        "mixed-block-note-comparison-continuations": len(note_continuations) // 3,
        NOTE_PREFLIGHT_FAMILY: len(NOTE_PREFLIGHT_CASES),
        "mixed-block-v5-orchard-admission": 2,
        SHIELDED_FAMILY: len(SHIELDED_CASES),
        checked.FAMILY: len(checked_cases),
        **adequacy_families,
    }
    require(all(value > 0 for value in families.values()), "mixed block context omitted a mandatory evidence family")
    return ContextEvidence(families, cases, artifacts, commands)
