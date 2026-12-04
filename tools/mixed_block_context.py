"""Retained-context qualification for the source-bound mixed block endpoint."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, replace
from hashlib import blake2b, sha256
import json
from pathlib import Path
from typing import Any, Iterable

from historical_capture import SessionCapture, records
from historical_mixed_block_commitments import compare_native
from historical_v5_bytes import _strict_equal, _strict_load
from mixed_block_reference import evaluate, expected_trace
from observations import fresh_pass, identity, source_closure
from qualification import QualificationError, require, run_process
from zip244_reference import parse as parse_v5

Json = dict[str, Any]

Transition = tuple[bytes, Json, bytes, Json, bytes, Json]


@dataclass(frozen=True)
class _Stage:
    lane: str
    observation: Json
    corpus: Path
    manifest: Json
    profile: Json
    index: dict[int, Json]
    controls: dict[str, Json]
    transitions: dict[int, Transition]
    states: dict[int, Json]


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


def _rows(path: Path, label: str) -> list[Json]:
    try:
        raw = path.read_bytes()
    except OSError as error:
        raise QualificationError(f"{label}: cannot read JSONL: {error}") from error
    require(raw.endswith(b"\n"), f"{label}: JSONL is not LF-terminated")
    result = []
    for number, line in enumerate(raw[:-1].split(b"\n"), 1):
        require(line and not line.endswith(b"\r"), f"{label}: malformed line {number}")
        value = _strict_load(line.decode("utf-8"), f"{label}[{number}]")
        require(isinstance(value, dict), f"{label}: line {number} is not an object")
        result.append(value)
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
    corpus = root / "corpora" / name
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


def _states(runtime: Path, index: dict[int, Json], manifest: Json, lane: str) -> dict[int, Json]:
    events_path = runtime / "events.jsonl"
    rows = _rows(events_path, f"{lane} events")
    selected: dict[int, Json] = {}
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
    return selected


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
    states = _states(runtime, index, manifest, lane)
    return _Stage(lane, row, corpus, manifest, profile, index, controls, transitions, states)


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
    ordered = (("nu6_3", 0x37A5165B, "history-and-authorization"),
               ("nu6_2", 0xC8E71055, "history-and-authorization"),
               ("nu6_1", 0xC8E71055, "history-and-authorization"),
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
    reset = any(type(value) is int and value == height for value in activations.values())
    return rule, branch, reset


def _prefix(stage: _Stage, output: Path, identifier: str, height: int, *,
            completion: bool = True) -> tuple[Path, Path | None, int, tuple[Json, ...]]:
    require(1 <= height <= stage.manifest["lastHeight"], f"{identifier}: target height is outside retained originals")
    require(height - 1 in stage.states and height in stage.states, f"{identifier}: before/after compared state is absent")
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
    require(observed.get("request") == invocation.request and observed.get("provider") == "lean-staged"
            and observed.get("status") == "ok", f"{label}: probe did not accept the exact request")
    _strict_equal(observed.get("block"), reference["block"], f"{label}.block")
    for key in ("span", "headerSpan", "countSpan", "transactionRoot", "authorizationRoot", "legacyTailMutated", "duplicateTxids"):
        _strict_equal(observed.get(key), reference[key], f"{label}.{key}")
    expected_occurrences = [{key: row[key] for key in ("ordinal", "format", "span", "txid", "authorizationLeaf")}
                            for row in reference["occurrences"]]
    _strict_equal(observed.get("occurrences"), expected_occurrences, f"{label}.occurrences")
    _strict_equal(observed.get("combined"),
                  reference["combinedCommitment"] if invocation.header_rule == "history-and-authorization" else None,
                  f"{label}.combined")
    _strict_equal(observed.get("trace"), expected_trace(invocation.reference_request, reference), f"{label}.trace")
    _assert_trace(observed.get("trace"), label)


def _assert_context_identity(observed: Json, invocation: ContextInvocation, label: str) -> None:
    _strict_equal(observed.get("restored"), invocation.before, f"{label}.restored")
    _strict_equal(observed.get("effective"), invocation.effective, f"{label}.effective")
    _strict_equal(observed.get("before"), invocation.effective, f"{label}.before")
    if invocation.identifier == IDS["foreign"]:
        expected = {**invocation.before, "historyRoot": invocation.request["parentHistoryRoot"]}
        _strict_equal(invocation.effective, expected, f"{label}.foreign-substitution")
    if invocation.identifier == IDS["missing"]:
        expected = {**invocation.before, "historyRoot": None, "historyBranch": None, "historyLeaves": None}
        _strict_equal(invocation.effective, expected, f"{label}.history-deletion")


def _assert_context_success(reference: Json, observed: Json, invocation: ContextInvocation, label: str) -> None:
    _assert_source_result(reference, observed, invocation, label)
    _assert_context_identity(observed, invocation, label)
    scope = "completion" if invocation.finalize is not None else "header-component"
    require(observed.get("scope") == scope and observed.get("headerRule") == invocation.header_rule
            and observed.get("branch") == invocation.branch and observed.get("historyReset") is invocation.history_reset,
            f"{label}: selected policy is not the target phase")
    if scope == "completion":
        require(invocation.after is not None, f"{label}: completion invocation lacks expected next state")
        _strict_equal(observed.get("next"), invocation.after, f"{label}.next")
    else:
        require("next" not in observed, f"{label}: header component returned a successor")


def _assert_component_refusal(observed: Json, invocation: ContextInvocation, *, kind: str, code: str, label: str,
                              require_header: bool = False) -> None:
    _strict_equal(observed.get("request"), invocation.request, f"{label}.request")
    require(observed.get("provider") == "lean-staged" and observed.get("status") == "refused"
            and observed.get("kind") == kind and observed.get("code") == code, f"{label}: wrong refusal")
    require(observed.get("scope") == "header-component" and "next" not in observed,
            f"{label}: component failure published a successor")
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
    argv = [str(Path(arguments.mixed_probe)), str(Path(arguments.sha_backend)), str(Path(arguments.blake_backend)),
            str(invocation.prefix), str(invocation.received_at)]
    if without_history:
        require(finalize is None, f"{label}: missing-history call cannot finalize")
        argv.append("--without-history")
    elif finalize is not None:
        argv.append(str(finalize))
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=120, stdin=request_path)
    response = _read_response(Path(stdout), label)
    _strict_equal(response.get("request"), invocation.request, f"{label}.request")
    response_path = output / f"{label}.response.json"
    _dump(response_path, response)
    command = commands[-1]
    command.update(id=label, invocation=invocation.identifier, height=invocation.height,
                   scope="completion" if finalize is not None else "header-component", executions=1,
                   expectedTrace=expected_trace(invocation.reference_request))
    artifacts.extend((identity(request_path), identity(response_path), command["stdout"], command["stderr"]))
    return response

def _assert_continuation_session(rows: list[Json]) -> None:
    expected = (IDS["poison"], IDS["healthy"], IDS["followup"])
    require(len(rows) == len(expected) and tuple(row.get("request", {}).get("id") for row in rows) == expected,
            "continuation response IDs or order differ")
    poison, healthy, followup = rows
    require(poison.get("provider") == "lean-staged" and poison.get("status") == "refused"
            and poison.get("kind") == "complete" and poison.get("code") == "combined-receipt",
            "continuation poison did not fail at the combined receipt")
    require(healthy.get("provider") == "lean-staged" and healthy.get("status") == "ok",
            "continuation healthy H34 was not accepted")
    require(followup.get("provider") == "lean-staged" and followup.get("status") == "ok",
            "continuation H35 was not accepted")
    required = ((poison, ("initialRetained",)), (healthy, ("initialRetained", "installed")),
                (followup, ("consumedInstalled", "installed")))
    for row, fields in required:
        equality = row.get("stateEquality")
        require(isinstance(equality, dict) and equality.get("scheme") == "State.fields"
                and all(equality.get(field) is True for field in fields),
                "continuation lacks a complete retained-state comparison")


def _assert_reset_continuation_session(rows: list[Json]) -> None:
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


def _continuation(root: Path, output: Path, arguments: Any, mixed: ContextInvocation, poison: ContextInvocation,
                  healthy: ContextInvocation, followup: ContextInvocation, poisoned_finalize: Path,
                  commands: list[Json], artifacts: list[Json], *, reset_after_healthy: bool = False) -> list[Json]:
    require(mixed.finalize is not None and followup.finalize is not None,
            "continuation lacks genuine H34 or H35 receipt boundaries")
    label = IDS["continuation_reset"] if reset_after_healthy else IDS["continuation"]
    request_path = output / f"{label}.request.jsonl"
    _dump_lines(request_path, (poison.request, healthy.request, followup.request))
    mode = "--continuation-reset-after-healthy" if reset_after_healthy else "--continuation"
    argv = [str(Path(arguments.mixed_probe)), str(Path(arguments.sha_backend)), str(Path(arguments.blake_backend)),
            mode, str(mixed.prefix), str(mixed.received_at), str(poisoned_finalize),
            str(mixed.finalize), str(followup.received_at), str(followup.finalize)]
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=120, stdin=request_path)
    responses = _rows(Path(stdout), label)
    if reset_after_healthy:
        try:
            _assert_continuation_session(responses)
        except QualificationError:
            pass
        else:
            raise QualificationError("reset control was accepted by the positive continuation comparator")
        _assert_reset_continuation_session(responses)
    else:
        _assert_continuation_session(responses)
    response_path = output / f"{label}.response.jsonl"
    _dump_lines(response_path, responses)
    command = commands[-1]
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
    _, stdout, _ = run_process(root, output, label, [str(Path(arguments.mixed_native))], commands, timeout=120,
                                stdin=request_path)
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
                             before, before, after, rule, branch, reset, original, receipts)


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
                             rule, branch, reset, {"construction": "transparent V4 at same parent", "donor": donor}, ())


def _control(stage: _Stage, output: Path, identifier: str, control_name: str, *, job: int) -> ContextInvocation:
    control = stage.controls.get(control_name)
    require(isinstance(control, dict), f"{identifier}: retained control is absent")
    height, parent = control.get("parentHeight"), control.get("parentHash")
    require(type(height) is int and height + 1 in stage.index and parent == stage.index[height]["blockHash"],
            f"{identifier}: control parent is not an original contiguous parent")
    require(control.get("sourceStage") == "commit" and control.get("target") == "nu5_branch_id"
            and control.get("sourceCode") == "zebra_rejected"
            and control.get("sourceDetail") == "Block { source: WrongTransactionConsensusBranchId }",
            f"{identifier}: the pinned source did not observe a wrong branch")
    raw = _raw(stage.corpus, control, identifier)
    target = height + 1
    before = _state_view(stage.states[height], stage.manifest, f"{identifier} before")
    after = _state_view(stage.states[target], stage.manifest, f"{identifier} after")
    rule, branch, reset = _policy(stage.profile, target)
    prefix, _, received_at, _ = _prefix(stage, output, identifier, target, completion=False)
    request = _request(identifier, raw, job=job)
    reference_request = {**request, "parentHistoryRoot": before["historyRoot"]}
    return ContextInvocation(identifier, stage.lane, target, request, reference_request, prefix, received_at, None,
                             before, before, after, rule, branch, reset, control, ())


def _nonzero_terminator(invocation: ContextInvocation) -> ContextInvocation:
    raw = bytes.fromhex(invocation.request["sourceHex"])
    reference = evaluate(invocation.reference_request)
    parent = bytes.fromhex(invocation.before["historyRoot"])[::-1]
    authorization = bytes.fromhex(reference["authorizationRoot"])[::-1]
    combined = blake2b(parent + authorization + b"\x01" + b"\0" * 31, digest_size=32,
                       person=b"ZcashBlockCommit").digest()
    require(raw[68:100] != combined, "nonzero terminator did not change the header")
    changed = raw[:68] + combined + raw[100:]
    request = _request(IDS["terminator"], changed, job=invocation.request["job"] + 100)
    reference_request = {**request, "parentHistoryRoot": invocation.before["historyRoot"]}
    return ContextInvocation(IDS["terminator"], invocation.lane, invocation.height, request, reference_request,
                             invocation.prefix, invocation.received_at, None, invocation.before, invocation.effective, None,
                             invocation.header_rule, invocation.branch, invocation.history_reset,
                             {"source": "same-original-with-nonzero-header-terminator"}, ())


def _mutated_transaction_root(invocation: ContextInvocation) -> ContextInvocation:
    raw = bytearray(bytes.fromhex(invocation.request["sourceHex"]))
    raw[36] ^= 1
    request = _request(IDS["transaction_root"], bytes(raw), job=invocation.request["job"] + 101)
    reference_request = {**request, "parentHistoryRoot": invocation.before["historyRoot"]}
    return ContextInvocation(IDS["transaction_root"], invocation.lane, invocation.height, request, reference_request,
                             invocation.prefix, invocation.received_at, None, invocation.before, invocation.effective, None,
                             invocation.header_rule, invocation.branch, invocation.history_reset,
                             {"source": "same-original-with-mutated-header-transaction-root"}, ())


def _foreign_parent(invocation: ContextInvocation) -> ContextInvocation:
    actual = invocation.before["historyRoot"]
    require(actual is not None, "foreign-parent control requires actual history")
    foreign = "00" * 32 if actual != "00" * 32 else "ff" * 32
    request = {**invocation.request, "id": IDS["foreign"], "job": invocation.request["job"] + 102,
               "parentHistoryRoot": foreign}
    effective = {**invocation.before, "historyRoot": foreign}
    return ContextInvocation(IDS["foreign"], invocation.lane, invocation.height, request, request,
                             invocation.prefix, invocation.received_at, None, invocation.before, effective, None,
                             invocation.header_rule, invocation.branch, invocation.history_reset,
                             {"source": "unchanged-original-with-foreign-parent"}, ())


def _missing_parent(invocation: ContextInvocation) -> ContextInvocation:
    request = {**invocation.request, "id": IDS["missing"], "job": invocation.request["job"] + 103}
    effective = {**invocation.before, "historyRoot": None, "historyBranch": None, "historyLeaves": None}
    return ContextInvocation(IDS["missing"], invocation.lane, invocation.height, request,
                             {**request, "parentHistoryRoot": invocation.before["historyRoot"]}, invocation.prefix,
                             invocation.received_at, None, invocation.before, effective, None, invocation.header_rule,
                             invocation.branch, invocation.history_reset,
                             {"source": "unchanged-original-without-history"}, ())


def _poison_finalize(output: Path, invocation: ContextInvocation) -> Path:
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
    path = output / f"{IDS['poison']}.finalize.jsonl"
    _dump_lines(path, [poisoned])
    return path


def contexts(root: Path, output: Path, arguments: Any) -> ContextEvidence:
    """Run retained genuine contexts and their component-scoped controls.

    No replay, snapshot import, or new parent-state transport is created here:
    every parent is reconstructed by the unchanged Historical.Protocol stream.
    """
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

    nu5_activations = nu5.profile["consensus"]["activations"]
    nu6_activations = nu6.profile["consensus"]["activations"]
    require(nu5_activations.get("heartwood") == 8 and nu5_activations.get("canopy") == 30
            and nu5_activations.get("nu5") == 32, "configured-regtest-nu5 activation schedule differs")
    require(nu6_activations.get("nu6") == 280, "configured-regtest-nu6 activation schedule differs")

    selected = [
        _invocation(nu5, output, IDS["heartwood"], 8, job=81_008),
        _invocation(nu5, output, IDS["canopy"], 30, job=81_030),
        _invocation(nu5, output, IDS["before"], 31, job=81_031),
        _invocation(nu5, output, IDS["at"], 32, job=81_032),
        _all_pre_v5(nu5, output, IDS["after"], job=81_035),
        _invocation(nu5, output, IDS["mixed"], 34, job=81_034),
        _invocation(nu6, output, IDS["nu6"], 280, job=82_280),
    ]
    by_id = {item.identifier: item for item in selected}
    mixed = by_id[IDS["mixed"]]
    reference = evaluate(mixed.reference_request)
    formats = {row["format"] for row in reference["occurrences"]}
    require({"v4", "v5"} <= formats, "configured-regtest-nu5 H34 is not the required genuine V4/V5 mix")
    require(by_id[IDS["after"]].height > nu5_activations["nu5"], "post-NU5 all-pre-V5 witness is not post-NU5")
    for required, expected_rule in ((IDS["heartwood"], "activation-zero"), (IDS["canopy"], "parent-history"),
                                    (IDS["before"], "parent-history"), (IDS["at"], "history-and-authorization"),
                                    (IDS["mixed"], "history-and-authorization"),
                                    (IDS["nu6"], "history-and-authorization")):
        require(by_id[required].header_rule == expected_rule, f"{required}: selected wrong policy phase")
    require(by_id[IDS["at"]].history_reset and by_id[IDS["nu6"]].history_reset,
            "activation contexts do not select history reset")
    require(by_id[IDS["nu6"]].before["historyRoot"] != by_id[IDS["nu6"]].after["historyRoot"],
            "NU6 reset did not preserve the old parent distinctly from the new history")

    branch_control = _control(nu5, output, IDS["branch"], "nu5-wrong-branch-id", job=81_132)
    invocations = tuple(selected + [branch_control])
    commands: list[Json] = []
    cases: list[Json] = []
    artifacts: list[Json] = []
    expected: dict[str, Json] = {}
    for invocation in invocations:
        expected[invocation.identifier] = _record_expected(output, invocation)
        artifacts.append(expected[invocation.identifier]["artifact"])
        artifacts.append(identity(invocation.prefix))
        if invocation.finalize is not None:
            artifacts.append(identity(invocation.finalize))

    for invocation in selected:
        response = _probe(root, output, invocation.identifier, arguments, invocation, commands, artifacts,
                          finalize=invocation.finalize)
        _assert_context_success(expected[invocation.identifier]["reference"], response, invocation, invocation.identifier)
        # For history-and-authorization eras, the actual completion receipt must
        # bind the retained old root and independently derived combined value.
        if invocation.finalize is not None and invocation.header_rule == "history-and-authorization":
            receipt = [row for row in invocation.receipts if isinstance(row, dict)
                       and isinstance(row.get("job"), dict) and row["job"].get("kind") == 13]
            history = receipt[0]["job"].get("history") if len(receipt) == 1 else None
            require(len(receipt) == 1 and isinstance(history, dict)
                    and receipt[0].get("blockCommitment") == expected[invocation.identifier]["reference"]["combinedCommitment"]
                    and history.get("root") == invocation.before["historyRoot"],
                    f"{invocation.identifier}: genuine native combined receipt is not bound to the old parent")
        cases.append({"id": invocation.identifier, "height": invocation.height,
                      "sourceRawSha256": sha256(bytes.fromhex(invocation.request["sourceHex"])).hexdigest(),
                      "status": "ok", "scope": response["scope"], "headerRule": invocation.header_rule,
                      "branch": invocation.branch, "historyReset": invocation.history_reset, "executions": 1})
    cases.append({"id": IDS["echo"], "invocation": mixed.identifier, "height": mixed.height,
                  "scope": "decoded primitive exchanges", "status": "passed",
                  "kind": "transport", "code": "exact-echo-truthful", "executions": 1,
                  "expectedTrace": expected[mixed.identifier]["trace"]})

    branch_response = _probe(root, output, branch_control.identifier, arguments, branch_control, commands, artifacts,
                             finalize=None)
    _assert_component_refusal(branch_response, branch_control, kind="prepare", code="transaction-version",
                              label=branch_control.identifier)
    cases.append({"id": branch_control.identifier, "height": branch_control.height, "scope": "header-component",
                  "status": branch_response["status"], "kind": "prepare", "code": "transaction-version",
                  "executions": 1})

    _native(root, output, arguments, mixed, expected[mixed.identifier]["reference"], commands, artifacts)
    next(row for row in cases if row["id"] == mixed.identifier).update(
        nativeScope="pinned-zebra-production", nativeExecutions=1)

    missing = _missing_parent(mixed)
    missing_response = _probe(root, output, missing.identifier, arguments, missing, commands, artifacts,
                              finalize=None, without_history=True)
    _assert_component_refusal(missing_response, missing, kind="header", code="missing-parent-history",
                              label=missing.identifier)
    cases.append({"id": missing.identifier, "height": missing.height, "scope": "header-component",
                  "status": missing_response["status"], "kind": "header", "code": "missing-parent-history",
                  "executions": 1})

    foreign = _foreign_parent(mixed)
    foreign_response = _probe(root, output, foreign.identifier, arguments, foreign, commands, artifacts, finalize=None)
    _assert_component_refusal(foreign_response, foreign, kind="header", code="combined-commitment",
                              label=foreign.identifier, require_header=True)
    cases.append({"id": foreign.identifier, "height": foreign.height, "scope": "header-component",
                  "status": foreign_response["status"], "kind": "header", "code": "combined-commitment",
                  "executions": 1})

    wrong_root = _mutated_transaction_root(mixed)
    wrong_root_response = _probe(root, output, wrong_root.identifier, arguments, wrong_root, commands, artifacts,
                                 finalize=None)
    _assert_component_refusal(wrong_root_response, wrong_root, kind="prepare", code="transaction-root",
                              label=wrong_root.identifier)
    cases.append({"id": wrong_root.identifier, "height": wrong_root.height, "scope": "header-component",
                  "status": wrong_root_response["status"], "kind": "prepare", "code": "transaction-root",
                  "executions": 1})

    terminator = _nonzero_terminator(mixed)
    terminator_response = _probe(root, output, terminator.identifier, arguments, terminator, commands, artifacts,
                                 finalize=None)
    _assert_component_refusal(terminator_response, terminator, kind="header", code="combined-commitment",
                              label=terminator.identifier, require_header=True)
    cases.append({"id": terminator.identifier, "height": terminator.height, "scope": "header-component",
                  "status": terminator_response["status"], "kind": "header", "code": "combined-commitment",
                  "executions": 1})

    poisoned_finalize = _poison_finalize(output, mixed)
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
    artifacts.append(identity(followup.finalize))
    poison_response, healthy_response, followup_response = _continuation(
        root, output, arguments, mixed, poison, healthy, followup, poisoned_finalize, commands, artifacts)
    _assert_context_identity(poison_response, poison, IDS["poison"])
    require(poison_response.get("scope") == "completion" and "next" not in poison_response
            and poison_response.get("headerRule") == poison.header_rule and poison_response.get("branch") == poison.branch
            and poison_response.get("historyReset") is poison.history_reset,
            "native combined receipt poison did not fail after header checking")
    _strict_equal(poison_response.get("trace"), expected[poison.identifier]["trace"], f"{IDS['poison']}.trace")
    _assert_trace(poison_response.get("trace"), IDS["poison"])
    _assert_context_success(expected[healthy.identifier]["reference"], healthy_response, healthy, IDS["healthy"])
    _assert_context_success(expected[followup.identifier]["reference"], followup_response, followup, IDS["followup"])
    reset_poison, reset_healthy, reset_followup = _continuation(
        root, output, arguments, mixed, poison, healthy, followup, poisoned_finalize, commands, artifacts,
        reset_after_healthy=True)
    _assert_context_identity(reset_poison, poison, IDS["continuation_reset"])
    _assert_context_success(expected[healthy.identifier]["reference"], reset_healthy, healthy,
                            IDS["continuation_reset"] + ".healthy")
    _strict_equal(reset_followup.get("request"), followup.request, f"{IDS['continuation_reset']}.request")
    require(reset_followup.get("provider") == "lean-staged" and reset_followup.get("scope") == "completion"
            and reset_followup.get("status") == "refused" and reset_followup.get("kind") == "prepare"
            and reset_followup.get("code") == "parent" and "next" not in reset_followup,
            "reset control did not expose a failed H35 parent check")
    for field in ("restored", "effective", "before"):
        _strict_equal(reset_followup.get(field), mixed.before, f"{IDS['continuation_reset']}.{field}")
    reset_trace = expected[followup.identifier]["trace"]
    if reset_trace[-1]["requests"][0]["stage"] == "blockCommitment":
        reset_trace = reset_trace[:-1]
    _strict_equal(reset_followup.get("trace"), reset_trace, f"{IDS['continuation_reset']}.trace")
    _assert_trace(reset_followup.get("trace"), IDS["continuation_reset"])
    cases.append({"id": IDS["poison"], "height": mixed.height, "scope": "completion",
                  "status": poison_response["status"], "kind": "complete", "code": "combined-receipt",
                  "followup": IDS["healthy"], "executions": 1})
    cases.append({"id": IDS["healthy"], "height": mixed.height, "scope": "completion",
                  "status": healthy_response["status"], "next": healthy_response["next"],
                  "followup": IDS["followup"], "executions": 1})
    cases.append({"id": IDS["followup"], "height": followup.height, "scope": "completion",
                  "status": followup_response["status"], "next": followup_response["next"], "executions": 1})
    cases.append({"id": IDS["continuation"], "scope": "retained-continuation", "status": "passed",
                  "requests": [poison.identifier, healthy.identifier, followup.identifier], "executions": 3})
    cases.append({"id": IDS["continuation_reset"], "scope": "retained-continuation-reset-control",
                  "status": reset_followup["status"], "kind": "prepare", "code": "parent",
                  "requests": [poison.identifier, healthy.identifier, followup.identifier], "executions": 3})

    # Original raw inputs, retained state/comparison evidence, and all generated
    # artifacts are rechecked after the probes so a stale replacement cannot be
    # credited by an otherwise identical contextual outcome.
    for stage in (nu5, nu6):
        require(fresh_pass(stage.observation, contract=contract, source=source, toolchains=toolchains),
                f"{stage.lane}: fresh source/profile/toolchain binding changed during contextual check")
        for height, row in stage.index.items():
            if height in {invocation.height for invocation in invocations if invocation.lane == stage.lane}:
                _raw(stage.corpus, row, f"{stage.lane} H{height} recheck")
    _raw(nu5.corpus, branch_control.original, f"{branch_control.identifier} raw recheck")
    all_invocations = (*invocations, missing, foreign, wrong_root, terminator, poison, healthy, followup)
    require(len({item.identifier for item in all_invocations}) == len(all_invocations),
            "context invocation identity collision")
    required_cases = {IDS[key] for key in ("mixed", "heartwood", "canopy", "before", "at", "after", "branch",
                                            "nu6", "missing", "foreign", "transaction_root", "terminator",
                                            "echo", "poison", "healthy", "followup", "continuation",
                                            "continuation_reset")}
    require(len(cases) == len({row["id"] for row in cases}) and {row["id"] for row in cases} == required_cases,
            "contextual evidence omitted, duplicated, or substituted a required case")
    families = {"mixed-block-policy": len(selected), "mixed-block-admission": 1, "mixed-block-zebra": 1,
                "mixed-block-continuation": 1, "mixed-block-continuation-reset-control": 1}
    require(all(value > 0 for value in families.values()), "mixed block context omitted a mandatory evidence family")
    return ContextEvidence(families, cases, artifacts, commands)
