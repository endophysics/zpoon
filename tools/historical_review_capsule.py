#!/usr/bin/env python3
"""Export and verify the small, derived historical review witness capsule."""
from __future__ import annotations

import argparse
from difflib import unified_diff
from hashlib import sha256 as hash_bytes
import json
from pathlib import Path
import subprocess
import sys

from historical_capture import SessionCapture, records, require
from historical_mutation import apply_rust_edit
from historical_native_mutation import (
    IRONWOOD_WHOLE_BUNDLE,
    NU7_OLD_BRANCH_SCRIPT,
    REJECT_TO_ACCEPT,
)
from historical_nu63_evidence import BRANCH, MIXED_PROOF_CONTROL, PREFIX_INDEX_SHA256, SAPLING_ANCHOR_CONTROL
from integrity import read_contract
from observations import fresh_pass, identity, sha256, source_closure

ROOT = Path(__file__).resolve().parents[1]
PROFILE = "configured-regtest-nu63"
CASES = {
    "mixed-repair": (424, 15, None),
    "mixed-proof": (424, 15, MIXED_PROOF_CONTROL),
    "sapling-output-only": (425, 6, None),
    "sapling-repair": (429, 6, None),
    "sapling-proof": (429, 6, SAPLING_ANCHOR_CONTROL),
}
CONTEXTS = (423, 425, 426, 428, 430)
CORPUS_FILES = ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl")
FILES = ({"profile.json", "observations.json", "mutation/patch.diff"}
         | {f"corpus/{name}" for name in CORPUS_FILES}
         | {f"context/{height}.raw" for height in CONTEXTS}
         | {f"mutation/{name}.jsonl" for name in ("baseline", "candidate", "postflight")}
         | {f"cases/{role}/{name}" for role in CASES for name in (
             "block.raw", "native.stdin.jsonl", "native.stdout.jsonl", "native.frames.json",
             "worker.stdin.jsonl", "worker.stdout.jsonl", "worker.frames.json")})

# Mirrors validation-runner/src/historical_io.rs. The current historical
# receipt schema keeps its ordered tree-component serialization across NU7;
# the NSM reserve is an identity scalar, not a tree namespace.
HISTORICAL_SNAPSHOT_ERAS = ("nu6_3", "nu7")
HISTORICAL_SNAPSHOT_SOURCES = ("candidate", "canopy-reference")
HISTORICAL_SNAPSHOT_COMPONENTS = (
    "headers", "utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors",
    "saplingNullifiers", "historyPeaks", "prefix",
    "orchardAnchors", "orchardNullifiers", "ironwoodAnchors", "ironwoodNullifiers",
)
HISTORICAL_IDENTITY_FIELDS = (
    "height", "tip", "chainWork", "deferredValueBalance", "nsmValueBalance",
    "ironwoodRoot", "ironwoodLeafCount", "ironwoodValueBalance",
)
HISTORICAL_HEADER_CACHE_CAPACITY = 102 + 11
SNAPSHOT_RECEIPT_FIELDS = {
    "identity", "stateSha256", "completionSha256", "componentSha256", "counts", "bytes",
}
COMPARABLE_WHOLE_RECEIPTS = ("stateSha256", "completionSha256", "bytes")

# A selected NU7 capsule is deliberately separate from the five fixed NU6.3
# witnesses above.  It carries only the review-critical exchanges produced by
# both qualified NU7 lanes; it is not a replay corpus or a snapshot import.
NU7_SCHEMA_VERSION = 2
NU7_PROFILE_ROLES = {
    "primary": "configured-regtest-nu7",
    "funding": "configured-regtest-nu7-funding",
}
NU7_CASE_PROFILES = {
    "activation": "primary",
    "fee": "primary",
    "reissuance": "primary",
    "reject": "primary",
    "repair": "funding",
    "funding": "funding",
}
NU7_CASE_ROLES = tuple(NU7_CASE_PROFILES)
NU7_ROLE_CONTROLS = {
    "fee": "nu7-gross-miner-fees",
    "reject": "nu7-v5-old-branch-authorization",
    "funding": "nu7-funding-stale-recipient",
}
NU7_SOURCE = "canopy-reference"
NU7_SNAPSHOT_SOURCES = ("candidate", NU7_SOURCE)
NU7_NATIVE_ROLES = frozenset({"activation", "reissuance", "reject", "repair", "funding"})
NU7_CASE_STREAMS = ("native", "worker", "reference")
NU7_ROLE_STREAMS = {
    role: tuple(stream for stream in NU7_CASE_STREAMS if stream != "native" or role in NU7_NATIVE_ROLES)
    for role in NU7_CASE_ROLES
}
NU7_NATIVE_MUTATION = NU7_OLD_BRANCH_SCRIPT
NU7_MUTATION_FILES = {
    "mutation/receipt.json",
    "mutation/wire.stdin.jsonl",
    "mutation/original.stdout.jsonl",
    "mutation/original.frames.json",
    "mutation/baseline.stdout.jsonl",
    "mutation/candidate.stdout.jsonl",
    "mutation/postflight.stdout.jsonl",
    "mutation/patch.diff",
}


def _nu7_case_files(role: str) -> set[str]:
    return {f"cases/{role}.{suffix}" for suffix in ("raw", "json")} | {
        f"cases/{role}/{stream}.{suffix}"
        for stream in NU7_ROLE_STREAMS[role]
        for suffix in ("stdin.jsonl", "stdout.jsonl", "frames.json")
    }


NU7_FILES = ({"profiles/primary.json", "profiles/funding.json", "selection.json"}
             | NU7_MUTATION_FILES
             | set().union(*(_nu7_case_files(role) for role in NU7_CASE_ROLES)))


def _json(path: Path) -> dict:
    data, = records(path.read_bytes())
    return data


def _put(root: Path, name: str, contents: bytes | dict | list) -> None:
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(contents if isinstance(contents, bytes) else
                     (json.dumps(contents, sort_keys=True, separators=(",", ":")) + "\n").encode())


def _file(path: Path) -> dict:
    return {"bytes": path.stat().st_size, "sha256": sha256(path)}


def _one(matches, label: str):
    rows = list(matches)
    require(len(rows) == 1, f"expected exactly one {label}")
    return rows[0]


def _bound(path: Path, stage: dict, section: str) -> Path:
    require(identity(path) in stage[section], f"path is not bound to the current stage: {path.name}")
    return path


def _argv(stage: dict, flag: str) -> Path:
    argv = stage["command"]
    require(argv.count(flag) == 1 and argv[-1] != flag, f"stage lacks one {flag}")
    return Path(argv[argv.index(flag) + 1])


def _capture(runtime: Path, label: str, stage: dict) -> SessionCapture:
    return SessionCapture(*(_bound(runtime / "logs" / f"{label}.{name}.raw", stage, "evidence")
                            for name in ("stdin", "stdout")),
                          _bound(runtime / "frames" / f"{label}.jsonl", stage, "evidence"))


def _save_exchange(output: Path, role: str, mode: str, exchange: tuple) -> None:
    for suffix, content in zip(("stdin.jsonl", "stdout.jsonl", "frames.json"), exchange, strict=True):
        _put(output, f"cases/{role}/{mode}.{suffix}", content)


def _snapshot(event: dict) -> dict:
    require(event["comparisonOutcome"] == "identical" and event["snapshotRetention"] == "fullRawSnapshots",
            "review witness lacks a complete continuous state comparison")
    return {key: event[key] for key in ("state", "snapshots")}


def _hex(value, label: str) -> str:
    require(type(value) is str and len(value) == 64 and all(character in "0123456789abcdef" for character in value),
            f"{label} is not a canonical SHA-256 digest")
    return value


def _nu7_snapshot(row: dict, height: int, tip: str) -> None:
    require(isinstance(row, dict) and set(row) == {"eventOrder", "state", "snapshots", "storedNsmValueBalances"},
            "NU7 snapshot comparison receipt fields are not canonical")
    _verify_snapshot({key: row[key] for key in ("eventOrder", "state", "snapshots")}, height, tip)
    require(row["state"]["era"] == "nu7", "NU7 selected comparison did not retain a NU7 state")
    stored = row["storedNsmValueBalances"]
    require(isinstance(stored, dict) and set(stored) == set(NU7_SNAPSHOT_SOURCES)
            and len(set(stored.values())) == 1 and all(type(value) is int and value >= 0 for value in stored.values()),
            "NU7 snapshot has no canonical per-source stored NSM diagnostics")


def _rebased_frames(requests: bytes, replies: bytes, frames: list[dict], label: str) -> list[dict]:
    payloads = {"request": requests.splitlines(), "response": replies.splitlines()}
    offsets = {"request": 0, "response": 0}
    positions = {"request": 0, "response": 0}
    result = []
    for sequence, frame in enumerate(frames, 1):
        require(isinstance(frame, dict) and frame.get("direction") in payloads, f"{label}: malformed captured frame")
        direction = frame["direction"]
        position = positions[direction]
        require(position < len(payloads[direction]), f"{label}: capture frame exceeds its stream")
        payload = payloads[direction][position]
        require(frame.get("bytes") == len(payload) and frame.get("sha256") == hash_bytes(payload).hexdigest(),
                f"{label}: captured frame differs from its stream")
        result.append({"direction": direction, "sequence": sequence, "offset": offsets[direction],
                       "bytes": len(payload), "sha256": frame["sha256"]})
        positions[direction] += 1
        offsets[direction] += len(payload) + 1
    require(positions == {direction: len(rows) for direction, rows in payloads.items()},
            f"{label}: capture frames omit a stream record")
    return result


def _save_nu7_exchange(output: Path, role: str, mode: str, exchanges: list[tuple[bytes, bytes, list[dict]]]) -> None:
    requests = b"".join(exchange[0] for exchange in exchanges)
    replies = b"".join(exchange[1] for exchange in exchanges)
    frames = [frame for exchange in exchanges for frame in exchange[2]]
    _put(output, f"cases/{role}/{mode}.stdin.jsonl", requests)
    _put(output, f"cases/{role}/{mode}.stdout.jsonl", replies)
    _put(output, f"cases/{role}/{mode}.frames.json", _rebased_frames(requests, replies, frames, f"{role}: {mode}"))


def _one_request(capture: SessionCapture, predicate, label: str) -> int:
    return _one(capture.select_requests(predicate), label)


def _native_exchange(capture: SessionCapture, raw: bytes, role: str) -> tuple[dict, list, list, list[tuple[bytes, bytes, list[dict]]]]:
    project_at = _one_request(capture, lambda row: row.get("command") == "project"
                              and row.get("rawBlock") == raw.hex(), f"{role}: native project")
    project = capture.exchange(project_at)
    execute = capture.exchange(project_at + 2)
    project_request, = records(project[0])
    project_response, = records(project[1])
    execute_request, = records(execute[0])
    execute_response, = records(execute[1])
    require(project_request == {"schemaVersion": 2, "command": "project", "rawBlock": raw.hex()}
            and project_response.get("outcome") == "ok" and isinstance(project_response.get("block"), dict)
            and execute_request.get("schemaVersion") == 2 and execute_request.get("command") == "execute"
            and isinstance(execute_request.get("jobs"), list) and execute_response.get("outcome") == "ok"
            and isinstance(execute_response.get("receipts"), list),
            f"{role}: native exchange is not a raw-bound projection and receipt execution")
    return project_response["block"], execute_request["jobs"], execute_response["receipts"], [project, execute]


def _worker_exchange(capture: SessionCapture, raw_sha256: str, role: str) -> tuple[dict, list, object, list[tuple[bytes, bytes, list[dict]]]]:
    prepare_at = _one_request(capture, lambda row: row.get("command") == "prepare"
                               and isinstance(row.get("block"), dict) and row["block"].get("rawSha256") == raw_sha256,
                              f"{role}: worker prepare")
    prepare = capture.exchange(prepare_at)
    finalize = capture.exchange(prepare_at + 2)
    prepare_request, = records(prepare[0])
    prepare_response, = records(prepare[1])
    finalize_request, = records(finalize[0])
    finalize_response, = records(finalize[1])
    require(prepare_request.get("schemaVersion") == 2 and prepare_request.get("command") == "prepare"
            and isinstance(prepare_request.get("block"), dict) and prepare_response.get("outcome") == "prepared"
            and isinstance(prepare_response.get("jobs"), list) and finalize_request.get("schemaVersion") == 2
            and finalize_request.get("command") == "finalize" and isinstance(finalize_request.get("receipts"), list)
            and isinstance(finalize_response, dict),
            f"{role}: worker exchange is not a prepared raw-bound finalization")
    return prepare_request["block"], prepare_response["jobs"], finalize_response, [prepare, finalize]


def _worker_prepare_rejection(capture: SessionCapture, raw_sha256: str, role: str) -> tuple[dict, dict, list[tuple[bytes, bytes, list[dict]]]]:
    prepare_at = _one_request(capture, lambda row: row.get("command") == "prepare"
                               and isinstance(row.get("block"), dict) and row["block"].get("rawSha256") == raw_sha256,
                              f"{role}: worker prepare rejection")
    prepare = capture.exchange(prepare_at)
    request, = records(prepare[0])
    response, = records(prepare[1])
    require(request.get("schemaVersion") == 2 and request.get("command") == "prepare"
            and isinstance(request.get("block"), dict) and response.get("outcome") == "rejected"
            and "jobs" not in response,
            f"{role}: worker rejection unexpectedly dispatched native jobs")
    return request["block"], response, [prepare]


def _reference_exchange(capture: SessionCapture, raw: bytes, commit: bool, role: str) -> tuple[dict, list[tuple[bytes, bytes, list[dict]]]]:
    request_at = _one_request(capture, lambda row: row == {
        "schemaVersion": 2, "command": "validate", "rawBlock": raw.hex(), "commit": commit},
                              f"{role}: Zebra reference validation")
    request = capture.exchange(request_at)
    sent, = records(request[0])
    received, = records(request[1])
    require(sent == {"schemaVersion": 2, "command": "validate", "rawBlock": raw.hex(), "commit": commit}
            and received.get("outcome") in ("accepted", "rejected"),
            f"{role}: Zebra reference exchange is not an exact raw validation")
    return received, [request]


def export(report_path: Path, output: Path) -> str:
    from zpoon import toolchain_identities

    report = json.loads(report_path.read_bytes())
    stages = report["observations"]
    stage, mandatory = (_one((row for row in stages if row["scenario"] == selector), selector)
                        for selector in (PROFILE, "historical-adversarial"))
    contract = read_contract(ROOT / "requirements/current-contract.json")["digest"]
    source = source_closure(ROOT)
    require(report["status"] == "passed" and all(fresh_pass(row, contract=contract, source=source,
                toolchains=toolchain_identities(native=True)) for row in (stage, mandatory)),
            "capsule export requires passed configured and mandatory rows for the exact current source and contract")
    campaign_id = _one((row for row in mandatory["evidence"] if Path(row["path"]).name == "adversarial.json"), "mandatory campaign")
    campaign = Path(campaign_id["path"])
    results = json.loads(campaign.read_bytes())
    mutation = _one((row for row in results["experiments"] if row["id"] == IRONWOOD_WHOLE_BUNDLE.id), "native experiment")
    require(results["status"] == "passed" and results["tier"] == "mandatory" and results["selection"] == "complete"
            and results["contractSha256"] == contract and results["sourceSha256"] == source
            and mutation["direction"] == REJECT_TO_ACCEPT and mutation["outcome"] == "behavioral-kill"
            and mutation["postflight"]["inputsUnchanged"] and mutation["postflight"]["stageSourceUnchanged"],
            "mandatory campaign did not qualify the isolated whole-bundle mutation")
    runtime = _argv(stage, "--output")
    require(Path(stage["receipt"]["path"]).parent == runtime, "stage did not bind the primary runtime")
    corpus = _argv(stage, "--corpus")
    require(mutation["baseline"]["executable"] == identity(_argv(stage, "--canopy-adapter"), executable=True),
            "mutation baseline differs from the configured reference executable")
    profile = _bound(_argv(stage, "--profile"), stage, "inputs")
    event_path = _bound(runtime / "events.jsonl", stage, "evidence")
    events = records(event_path.read_bytes())
    primary = [(order, row) for order, row in enumerate(events) if row.get("lane") == "primary"]
    retained = _bound(runtime / "input-files.jsonl", stage, "evidence")
    retained_by_path = {row["path"]: row for row in records(retained.read_bytes())}
    native = _capture(runtime, "primary-modern-primitives", stage)
    worker = _capture(runtime, "primary-lean", stage)
    output.mkdir()
    _put(output, "profile.json", profile.read_bytes())
    for name in CORPUS_FILES:
        _put(output, f"corpus/{name}", _bound(corpus / name, stage, "inputs").read_bytes())
    index = records((output / "corpus/prefix.index.jsonl").read_bytes())

    def block(height):
        return _one(((order, row) for order, row in primary if row["kind"] == "block" and row["height"] == height),
                    f"H{height} accepted event")

    def snapshot(height, label):
        order, event = _one(((order, row) for order, row in primary if row["kind"] == "complete_state_equal"
                             and row["height"] == height and row["label"] == label), f"H{height} {label} comparison")
        return {"eventOrder": order, **_snapshot(event)}

    def raw(entry):
        relative = Path(entry["path"])
        require(not relative.is_absolute() and ".." not in relative.parts, "invalid retained raw path")
        name = f"inputs/corpus/{relative.as_posix()}"
        path = runtime / name
        require(retained_by_path[name] == {"path": name, **_file(path)} and sha256(path) == entry["rawSha256"],
                f"selected raw changed: {relative}")
        return path.read_bytes()

    data = {"contexts": {}, "cases": {}}
    for height in CONTEXTS:
        _put(output, f"context/{height}.raw", raw(index[height]))
        _, event = block(height)
        data["contexts"][str(height)] = {"accepted": event["candidate"]["response"], "snapshot": snapshot(height, "accepted")}
    for role, (height, kind, control) in CASES.items():
        if not control:
            order, event = block(height)
            entry = index[height]
            receipts = event["acceptedLedgerObservation"]["primitiveReceipts"]
            comparison = {"accepted": snapshot(height, "accepted")}
        else:
            order, event = _one(((n, row) for n, row in primary if row["kind"] == "consensus_control"
                                 and row["control"]["name"] == control), control)
            entry = event["control"]
            receipts = event["primitiveBoundary"]["receipts"]
            comparison = {key: snapshot(height - 1, f"{control}-{key}") for key in ("before", "after")}
        raw_bytes = raw(entry)
        job = _one((row["job"] for row in receipts if (row["job"]["kind"], row["job"]["txIndex"]) == (kind, 1)), role)
        _put(output, f"cases/{role}/block.raw", raw_bytes)
        wire, stdout, frames = native.native_exchange(raw_bytes, job)
        require(records(stdout)[1]["receipts"] == receipts, f"{role}: native capture differs from the stage")
        _save_exchange(output, role, "native", (wire, stdout, frames))
        sequence, = worker.select_requests(lambda row: row.get("command") == "prepare"
                                           and row["block"]["rawSha256"] == entry["rawSha256"])
        prepare, finalize = worker.exchange(sequence), worker.exchange(sequence + 2)
        _save_exchange(output, role, "worker", tuple(a + b for a, b in zip(prepare, finalize, strict=True)))
        reference = _one(event["references"], "continuous Zebra response")
        data["cases"][role] = {
            "eventOrder": order, "candidate": event["candidate"],
            "reference": {key: reference[key] for key in ("outcome", "stage", "reasonCode") if key in reference},
            "comparison": comparison,
        }
    rows = (mutation["baseline"]["stdout"], mutation["candidate"]["stdout"], mutation["postflight"]["baseline"]["stdout"])
    for key, row in zip(("baseline", "candidate", "postflight"), rows, strict=True):
        path = Path(row["path"])
        require(identity(path) == row, f"mutation {key} output changed")
        _put(output, f"mutation/{key}.jsonl", path.read_bytes())
    path = Path(mutation["patch"]["path"])
    require(identity(path) == mutation["patch"] and _file(output / "cases/mixed-proof/native.stdin.jsonl") ==
            {key: mutation["selectedWire"][key] for key in ("bytes", "sha256")}, "mutation did not use this frozen raw exchange")
    _put(output, "mutation/patch.diff", path.read_bytes())
    _put(output, "observations.json", data)
    _put(output, "manifest.json", {
        "schemaVersion": 1, "profileId": PROFILE, "profileSha256": sha256(profile),
        "sourceSha256": source, "contractSha256": contract,
        "scope": "configured-regtest targeted historical witnesses, not public-chain replay",
        "origins": {"boundedObservationSha256": sha256(report_path), "primaryEventsSha256": sha256(event_path),
                    "mandatoryCampaignSha256": sha256(campaign), "nativeMutationSha256": mutation["report"]["sha256"]},
        "mutation": {"id": mutation["id"], "direction": mutation["direction"],
                     "baselineProviderSha256": mutation["baseline"]["executable"]["sha256"],
                     "mutantProviderSha256": mutation["mutantExecutable"]["sha256"]},
        "files": {name: _file(output / name) for name in sorted(FILES)},
    })
    digest = sha256(output / "manifest.json")
    verify(output, digest)
    return digest


def _nu7_stage(report: dict, role: str, *, contract: str, source: str, toolchains: dict) -> tuple[dict, Path, Path, dict]:
    profile_id = NU7_PROFILE_ROLES[role]
    stage = _one((row for row in report["observations"] if row["scenario"] == profile_id), f"{profile_id} stage")
    require(fresh_pass(stage, contract=contract, source=source, toolchains=toolchains),
            f"{profile_id}: selected capsule requires a fresh qualified stage")
    runtime = _argv(stage, "--output")
    profile = _bound(_argv(stage, "--profile"), stage, "inputs")
    evidence = _bound(runtime / "events.jsonl", stage, "evidence")
    detail = stage.get("detail", {})
    ledger_key = "nu7Ledger" if role == "primary" else "nu7FundingLedger"
    ledger = detail.get(ledger_key)
    public = detail.get("nu7PublicParameterLedger") if role == "primary" else {"notApplicable": True}
    require(isinstance(ledger, dict) and ledger.get("profileId") == profile_id
            and ledger.get("profileSha256") == sha256(profile) and isinstance(public, dict) and public,
            f"{profile_id}: qualified ledger or public parameters are absent")
    return stage, runtime, profile, {"events": evidence, "ledger": ledger, "public": public}


def _event_value(event: dict, name: str, *, required: bool = True):
    candidate = event.get("candidate")
    rows = [event, event.get("control"), event.get("repair"), event.get("healthyOriginal"),
            event.get("original"), candidate.get("projection") if isinstance(candidate, dict) else None]
    values = [row[name] for row in rows if isinstance(row, dict) and name in row]
    if required:
        require(values, f"selected NU7 event omits {name}")
    if not values:
        return None
    require(all(value == values[0] for value in values), f"selected NU7 event has contradictory {name}")
    return values[0]


def _control_name(event: dict) -> str:
    control = event.get("control")
    name = control if isinstance(control, str) else control.get("name") if isinstance(control, dict) else None
    require(isinstance(name, str) and name, "selected NU7 event has no canonical control name")
    return name


def _event_candidate(event: dict) -> dict:
    candidate = event.get("candidate")
    if event.get("kind") == "block":
        response = candidate["response"]
        receipts = event["acceptedLedgerObservation"]["primitiveReceipts"]
    elif event.get("kind") == "consensus_control":
        response = candidate["response"]
        receipts = event["primitiveBoundary"]["receipts"]
    else:
        response = event.get("acceptedCandidateResponse")
        receipts = event.get("acceptedPrimitiveReceipts")
    require(isinstance(response, dict) and isinstance(receipts, list),
            "selected NU7 event has no canonical candidate response and receipts")
    return {"response": response, "receipts": receipts}


def _nu7_binding(event: dict, role: str) -> dict:
    kinds = {
        "activation": {"block"}, "reissuance": {"block"},
        "fee": {"consensus_control"}, "reject": {"consensus_control"}, "funding": {"consensus_control"},
        "repair": {"nu7_control_repair"},
    }
    require(event.get("kind") in kinds[role] and event.get("reviewCapsuleRole") == role,
            f"{role}: selected event kind or role is not canonical")
    height = _event_value(event, "height")
    raw_sha256 = _hex(_event_value(event, "rawSha256"), f"{role}: raw SHA-256")
    parent = _event_value(event, "parentHash")
    block = _event_value(event, "blockHash", required=False)
    if event["kind"] == "consensus_control":
        block = event["primitiveBoundary"]["blockHash"]
    require(type(height) is int and height > 0 and type(parent) is str and len(parent) == 64
            and all(character in "0123456789abcdef" for character in parent),
            f"{role}: selected raw context is not canonical")
    if block is not None:
        require(type(block) is str and len(block) == 64 and all(character in "0123456789abcdef" for character in block),
                f"{role}: selected block identity is not canonical")
    return {"height": height, "parentHash": parent, "blockHash": block, "rawSha256": raw_sha256}


def _bind_nu7_ledger(ledger: dict, event: dict, role: str, binding: dict) -> None:
    if role in ("activation", "reissuance"):
        row = ledger.get("landmarks", {}).get(role)
        require(isinstance(row, dict) and {key: row.get(key) for key in ("height", "blockHash", "rawSha256")} ==
                {key: binding[key] for key in ("height", "blockHash", "rawSha256")},
                f"{role}: selected event is not the qualified ledger landmark")
        return
    name = _control_name(event)
    control = ledger.get("controls", {}).get(name)
    target = event.get("target", event.get("control", {}).get("target") if isinstance(event.get("control"), dict) else None)
    require(isinstance(control, dict) and control.get("height") == binding["height"]
            and control.get("parentHash") == binding["parentHash"] and control.get("target") == target,
            f"{role}: selected event is not the qualified control binding")
    if role == "repair":
        repair = control.get("repair")
        require(isinstance(repair, dict) and repair.get("blockHash") == binding["blockHash"]
                and repair.get("rawSha256") == binding["rawSha256"]
                and repair.get("response") == _event_candidate(event)["response"],
                "repair: selected healthy original is not the qualified control repair")
    else:
        require(control.get("rawSha256") == binding["rawSha256"],
                f"{role}: selected raw bytes are not the qualified control")


def _stage_raw(runtime: Path, stage: dict, raw_sha256: str, role: str) -> bytes:
    inventory = _bound(runtime / "input-files.jsonl", stage, "evidence")
    rows = records(inventory.read_bytes())
    matches = [row for row in rows if isinstance(row, dict) and row.get("sha256") == raw_sha256
               and isinstance(row.get("path"), str) and row["path"].startswith("inputs/corpus/")]
    row = _one(matches, f"{role}: retained original raw bytes")
    path = runtime / row["path"]
    require(_file(path) == {key: row[key] for key in ("bytes", "sha256")},
            f"{role}: retained raw identity changed")
    return path.read_bytes()


def _nu7_snapshot_record(order: int, event: dict) -> dict:
    return {"eventOrder": order, "state": event["state"], "snapshots": event["snapshots"],
            "storedNsmValueBalances": event["storedNsmValueBalances"]}


def _nu7_comparisons(events: list[dict], order: int, event: dict, binding: dict, role: str) -> list[dict]:
    comparisons = [(position, row) for position, row in enumerate(events)
                   if row.get("kind") == "complete_state_equal" and row.get("lane") == "primary"]
    if role in ("fee", "reject", "funding"):
        name = _control_name(event)
        selected = []
        for label in ("before", "after"):
            found = _one(((position, row) for position, row in comparisons if row.get("height") == binding["height"] - 1
                          and row.get("label") == f"{name}-{label}"), f"{role}: {label} unchanged comparison")
            selected.append({"label": label, "snapshot": _nu7_snapshot_record(*found)})
        return selected
    selected = _one(((position, row) for position, row in comparisons if row.get("height") == binding["height"]
                     and row.get("label") == "accepted"), f"{role}: accepted comparison")
    return [{"label": "accepted", "snapshot": _nu7_snapshot_record(*selected)}]


def _nu7_case(event: dict, order: int, role: str, profile_role: str, profile_sha256: str, raw: bytes, comparisons: list[dict],
              candidate_block: dict | None, native_jobs: list | None, native_receipts: list | None,
              worker_block: dict, worker_jobs: list | None, worker_response: object, reference_response: dict,
              reference_commit: bool, funding_payment: dict | None = None) -> dict:
    binding = _nu7_binding(event, role)
    require(hash_bytes(raw).hexdigest() == binding["rawSha256"], f"{role}: selected raw bytes differ from their event")
    candidate = _event_candidate(event)
    if role in NU7_NATIVE_ROLES:
        require(candidate_block is not None and candidate_block["rawSha256"] == binding["rawSha256"]
                and worker_block == candidate_block and native_jobs == worker_jobs
                and native_receipts == candidate["receipts"] and worker_response == candidate["response"],
                f"{role}: worker and native exchanges do not reproduce the selected candidate")
    else:
        require(candidate_block is None and native_jobs is None and native_receipts is None and worker_jobs is None
                and worker_block["rawSha256"] == binding["rawSha256"] and candidate["receipts"] == []
                and worker_response == candidate["response"],
                f"{role}: pre-native rejection dispatched or fabricated native work")
    require(reference_response == _one(event.get("references", ()), f"{role}: Zebra response")
            and reference_response.get("outcome") == candidate["response"].get("outcome"),
            f"{role}: captured Zebra response differs from the selected event")
    case = {
        "schemaVersion": NU7_SCHEMA_VERSION, "role": role,
        "profile": {"profileId": NU7_PROFILE_ROLES[profile_role], "profileSha256": profile_sha256},
        "eventOrder": order, "eventKind": event["kind"], "referenceCommit": reference_commit,
        "original": {**binding, "bytes": len(raw)},
        "candidate": {"response": candidate["response"], "receipts": candidate["receipts"]},
        "reference": {"source": NU7_SOURCE, "response": reference_response},
        "comparisons": comparisons,
    }
    if funding_payment is not None:
        case["fundingPayment"] = funding_payment
    return case

def _identity_path(row: dict, label: str, *, executable: bool = False) -> Path:
    require(isinstance(row, dict) and set(row) == {"path", "bytes", "sha256"}
            and isinstance(row["path"], str) and type(row["bytes"]) is int and row["bytes"] > 0,
            f"{label}: identity is not canonical")
    _hex(row["sha256"], f"{label}: identity SHA-256")
    path = Path(row["path"])
    require(identity(path, executable=executable) == row, f"{label}: bound file changed")
    return path


def _portable_identity(row: dict, label: str) -> dict:
    _identity_path(row, label)
    return {key: row[key] for key in ("bytes", "sha256")}


def _nu7_adversarial_mutation(report: dict, *, contract: str, source: str,
                               toolchains: dict) -> tuple[dict, str]:
    stage = _one((row for row in report["observations"] if row.get("scenario") == "historical-adversarial"),
                 "historical-adversarial stage")
    primary = _one((row for row in report["observations"] if row.get("scenario") == NU7_PROFILE_ROLES["primary"]),
                   "configured NU7 primary stage")
    require(fresh_pass(stage, contract=contract, source=source, toolchains=toolchains),
            "NU7 capsule requires a fresh passed historical-adversarial stage")
    campaign_row = _one((row for row in stage["evidence"] if Path(row["path"]).name == "adversarial.json"),
                        "historical adversarial campaign")
    campaign_path = _identity_path(campaign_row, "historical adversarial campaign")
    campaign = json.loads(campaign_path.read_bytes())
    require(campaign.get("status") == "passed" and campaign.get("tier") == "mandatory"
            and campaign.get("selection") == "complete" and campaign.get("contractSha256") == contract
            and campaign.get("sourceSha256") == source,
            "historical-adversarial campaign is not the current complete mandatory observation")
    mutation = _one((row for row in campaign.get("experiments", ())
                     if row.get("id") == NU7_NATIVE_MUTATION.id),
                    "NU7 native authorization experiment")
    report_row = mutation.get("report")
    native_report = _identity_path(report_row, "NU7 native authorization report")
    _bound(native_report, stage, "evidence")
    recorded = json.loads(native_report.read_bytes())
    require(recorded == {key: value for key, value in mutation.items() if key not in {"report", "stageObservation"}},
            "NU7 native authorization campaign entry differs from its sealed report")
    stage_observation = _identity_path(mutation.get("stageObservation"), "NU7 native authorization stage")
    require(json.loads(stage_observation.read_bytes()) == primary,
            "NU7 native authorization did not use the selected bounded primary stage")
    return mutation, campaign_row["sha256"]


def _export_nu7_native_mutation(output: Path, mutation: dict, primary_profile: Path, reject_raw: bytes,
                                 reject_binding: dict) -> dict:
    experiment = NU7_NATIVE_MUTATION
    require(mutation.get("class") == "native-boundary" and mutation.get("observationLevel") == "genuine-native"
            and mutation.get("outcome") == "behavioral-kill" and mutation.get("direction") == REJECT_TO_ACCEPT,
            "NU7 authorization experiment is not a successful native reject-to-accept observation")
    inputs = mutation.get("inputs")
    require(isinstance(inputs, dict), "NU7 authorization experiment omits bound inputs")
    profile = _identity_path(inputs.get("profile"), "NU7 authorization profile")
    require(identity(primary_profile) == identity(profile), "NU7 authorization experiment used a different profile")
    raw_path = _identity_path(inputs.get("rawBlock"), "NU7 authorization raw block")
    require(raw_path.read_bytes() == reject_raw and _file(raw_path) == {
                "bytes": len(reject_raw), "sha256": reject_binding["rawSha256"]},
            "NU7 authorization experiment used bytes other than the selected raw rejection")
    control = inputs.get("control")
    require(isinstance(control, dict) and control.get("name") == NU7_ROLE_CONTROLS["reject"]
            and control.get("rawSha256") == reject_binding["rawSha256"]
            and control.get("parentHash") == reject_binding["parentHash"]
            and control.get("parentHeight") == experiment.height - 1,
            "NU7 authorization experiment is not bound to the selected old-branch control")
    parent = mutation.get("acceptedParent")
    require(isinstance(parent, dict) and parent.get("height") == experiment.height - 1
            and parent.get("blockHash") == reject_binding["parentHash"],
            "NU7 authorization experiment has a different accepted parent")
    source = ROOT / experiment.edit.path
    source_file = _identity_path(mutation.get("sourceFile"), "NU7 authorization source")
    require(source_file == source.resolve() and source_file.read_bytes() == source.read_bytes(),
            "NU7 authorization experiment source does not match the selected native edit")
    before = source.read_text()
    after = apply_rust_edit(before, experiment.edit)
    patch = "".join(unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                 f"a/{experiment.edit.path}", f"b/{experiment.edit.path}"))
    patch_path = _identity_path(mutation.get("patch"), "NU7 authorization patch")
    require(patch_path.read_text() == patch, "NU7 authorization patch does not match the selected source edit")
    changes = mutation.get("changes")
    require(changes == [{"path": experiment.edit.path, "before": _file(source)["sha256"],
                         "after": hash_bytes(after.encode()).hexdigest()}],
            "NU7 authorization report has a different source mutation")
    reference = _identity_path(inputs.get("reference"), "NU7 authorization baseline provider", executable=True)
    baseline = mutation.get("baseline")
    candidate = mutation.get("candidate")
    postflight = mutation.get("postflight")
    mutant = _identity_path(mutation.get("mutantExecutable"), "NU7 authorization mutant provider", executable=True)
    require(isinstance(baseline, dict) and baseline.get("executable") == identity(reference, executable=True)
            and isinstance(candidate, dict) and candidate.get("executable") == identity(mutant, executable=True)
            and isinstance(postflight, dict) and postflight.get("inputsUnchanged") is True
            and postflight.get("stageSourceUnchanged") is True,
            "NU7 authorization providers are not bound to the native experiment")
    wire = _identity_path(mutation.get("selectedWire"), "NU7 authorization selected wire")
    capture = SessionCapture(_identity_path(inputs.get("wire"), "NU7 authorization capture wire"),
                             _identity_path(inputs.get("stdout"), "NU7 authorization capture stdout"),
                             _identity_path(inputs.get("frames"), "NU7 authorization capture frames"))
    selected_wire, original_stdout, frames = capture.native_exchange(reject_raw, mutation.get("selectedJob"))
    require(wire.read_bytes() == selected_wire,
            "NU7 authorization selected wire differs from the captured raw exchange")
    target_index = experiment.control_receipt_index
    require(target_index is not None and mutation.get("wireSelection", {}).get("targetIndex") == target_index
            and mutation.get("baseline", {}).get("execution", {}).get("targetIndex") == target_index
            and mutation.get("candidate", {}).get("execution", {}).get("targetIndex") == target_index,
            "NU7 authorization experiment did not reach the exact H482 tx2 receipt ordinal")
    for label, row in (("baseline", baseline), ("candidate", candidate), ("postflight", postflight["baseline"])):
        _identity_path(row.get("stdout"), f"NU7 authorization {label} stdout")
    _put(output, "mutation/wire.stdin.jsonl", selected_wire)
    _put(output, "mutation/original.stdout.jsonl", original_stdout)
    _put(output, "mutation/original.frames.json", _rebased_frames(selected_wire, original_stdout, frames,
                                                                    "NU7 authorization original"))
    _put(output, "mutation/baseline.stdout.jsonl", Path(baseline["stdout"]["path"]).read_bytes())
    _put(output, "mutation/candidate.stdout.jsonl", Path(candidate["stdout"]["path"]).read_bytes())
    _put(output, "mutation/postflight.stdout.jsonl", Path(postflight["baseline"]["stdout"]["path"]).read_bytes())
    _put(output, "mutation/patch.diff", patch_path.read_bytes())
    receipt = {
        "schemaVersion": NU7_SCHEMA_VERSION,
        "id": experiment.id,
        "direction": experiment.direction,
        "profile": {"profileId": NU7_PROFILE_ROLES["primary"], "profileSha256": sha256(primary_profile)},
        "sourceFile": {"path": experiment.edit.path, **_file(source)},
        "programs": {"baseline": _portable_identity(baseline["executable"], "NU7 baseline provider"),
                     "mutant": _portable_identity(candidate["executable"], "NU7 mutant provider")},
        "raw": {"bytes": len(reject_raw), "sha256": reject_binding["rawSha256"]},
        "selectedJob": mutation["selectedJob"],
        "targetIndex": target_index,
        "expectedReceipt": mutation["expectedReceipt"],
        "expectedMutantReceipt": mutation["expectedMutantReceipt"],
        "patch": _portable_identity(mutation["patch"], "NU7 authorization patch"),
        "changes": changes,
        "baselineRustSha256": mutation["baselineRustSha256"],
        "mutantRustSha256": mutation["mutantRustSha256"],
    }
    _put(output, "mutation/receipt.json", receipt)
    return {"id": experiment.id, "profile": "primary", "height": experiment.height,
            "rawSha256": reject_binding["rawSha256"], "targetIndex": target_index}


def export_nu7(report_path: Path, output: Path) -> str:
    """Export a portable selection from the two passed, full NU7 stages."""
    from zpoon import toolchain_identities

    report = json.loads(report_path.read_bytes())
    contract = read_contract(ROOT / "requirements/current-contract.json")["digest"]
    source = source_closure(ROOT)
    toolchains = toolchain_identities(native=True)
    stages = {role: _nu7_stage(report, role, contract=contract, source=source, toolchains=toolchains)
              for role in NU7_PROFILE_ROLES}
    mutation, campaign_sha256 = _nu7_adversarial_mutation(
        report, contract=contract, source=source, toolchains=toolchains)
    output.mkdir()
    events_by_role = {}
    for role, (_, runtime, profile, _) in stages.items():
        _put(output, f"profiles/{role}.json", profile.read_bytes())
        events_by_role[role] = records((runtime / "events.jsonl").read_bytes())
    selected_events = {}
    for role in ("activation", "fee", "reissuance", "reject", "funding"):
        profile_role = NU7_CASE_PROFILES[role]
        events = events_by_role[profile_role]
        selected_events[role] = _one(((position, row) for position, row in enumerate(events)
                                      if row.get("lane") == "primary" and row.get("reviewCapsuleRole") == role
                                      and (role not in NU7_ROLE_CONTROLS
                                           or _control_name(row) == NU7_ROLE_CONTROLS[role])),
                                     f"{role}: selected event")
    funding_control = _control_name(selected_events["funding"][1])
    selected_events["repair"] = _one(((position, row) for position, row in enumerate(events_by_role["funding"])
                                      if row.get("reviewCapsuleRole") == "repair" and _control_name(row) == funding_control),
                                     "repair: selected funding repair")
    selected = {}
    for role, profile_role in NU7_CASE_PROFILES.items():
        stage, runtime, profile, _ = stages[profile_role]
        events = events_by_role[profile_role]
        order, event = selected_events[role]
        binding = _nu7_binding(event, role)
        _bind_nu7_ledger(stages[profile_role][3]["ledger"], event, role, binding)
        raw = _stage_raw(runtime, stage, binding["rawSha256"], role)
        worker = _capture(runtime, "primary-lean", stage)
        reference = _capture(runtime, "primary-canopy", stage)
        if role in NU7_NATIVE_ROLES:
            native = _capture(runtime, "primary-modern-primitives", stage)
            candidate_block, native_jobs, native_receipts, native_exchange = _native_exchange(native, raw, role)
            worker_block, worker_jobs, worker_response, worker_exchange = _worker_exchange(
                worker, binding["rawSha256"], role)
        else:
            candidate_block = native_jobs = native_receipts = native_exchange = worker_jobs = None
            worker_block, worker_response, worker_exchange = _worker_prepare_rejection(
                worker, binding["rawSha256"], role)
        reference_commit = event["kind"] in {"block", "nu7_control_repair"}
        reference_response, reference_exchange = _reference_exchange(reference, raw, reference_commit, role)
        funding_payment = None
        if role == "repair":
            funding_payment = stages["funding"][3]["ledger"].get("fundingPayments", {}).get(str(binding["height"]))
            require(isinstance(funding_payment, dict), "repair: qualified live funding payment is absent")
        case = _nu7_case(event, order, role, profile_role, sha256(profile), raw,
                         _nu7_comparisons(events, order, event, binding, role),
                         candidate_block, native_jobs, native_receipts, worker_block, worker_jobs, worker_response,
                         reference_response, reference_commit, funding_payment)
        _put(output, f"cases/{role}.raw", raw)
        _put(output, f"cases/{role}.json", case)
        if native_exchange is not None:
            _save_nu7_exchange(output, role, "native", native_exchange)
        _save_nu7_exchange(output, role, "worker", worker_exchange)
        _save_nu7_exchange(output, role, "reference", reference_exchange)
        selected[role] = {"profile": profile_role, "eventOrder": order, **binding}
    native_mutation = _export_nu7_native_mutation(
        output, mutation, stages["primary"][2], (output / "cases/reject.raw").read_bytes(), selected["reject"])
    _put(output, "selection.json", {
        "schemaVersion": NU7_SCHEMA_VERSION, "profiles": NU7_PROFILE_ROLES, "cases": selected,
        "nativeMutation": native_mutation,
        "publicParameterLedger": stages["primary"][3]["public"],
    })
    _put(output, "manifest.json", {
        "schemaVersion": NU7_SCHEMA_VERSION, "profiles": {
            role: {"profileId": profile_id, **_file(output / f"profiles/{role}.json")}
            for role, profile_id in NU7_PROFILE_ROLES.items()},
        "sourceSha256": source, "contractSha256": contract,
        "scope": "selected configured-NU7 historical exchanges, not public-chain replay or snapshot restoration",
        "origins": {"boundedObservationSha256": sha256(report_path),
                    "adversarialCampaignSha256": campaign_sha256,
                    "nativeMutationReportSha256": mutation["report"]["sha256"],
                    **{f"{role}EventsSha256": sha256(info["events"]) for role, (_, _, _, info) in stages.items()}},
        "files": {name: _file(output / name) for name in sorted(NU7_FILES)},
    })
    digest = sha256(output / "manifest.json")
    verify_nu7(output, digest)
    return digest


def _exchange(root: Path, role: str, mode: str) -> tuple[list, list]:
    base = root / f"cases/{role}"
    requests, replies = ((base / f"{mode}.{stream}.jsonl").read_bytes() for stream in ("stdin", "stdout"))
    frames = json.loads((base / f"{mode}.frames.json").read_bytes())
    slices = (requests.splitlines(), replies.splitlines())
    count = 3 if mode == "native" else 2
    require(len(frames) == 2 * count and all(len(items) == count for items in slices), f"{role}: {mode} capture truncated")
    for index, pair in enumerate(zip(*slices, strict=True)):
        request, reply = frames[2 * index:2 * index + 2]
        for frame, payload, direction in zip((request, reply), pair, ("request", "response"), strict=True):
            require(frame["direction"] == direction and frame["bytes"] == len(payload)
                    and frame["sha256"] == hash_bytes(payload).hexdigest(), f"{role}: {mode} frame mismatch")
        require(reply["sequence"] == request["sequence"] + 1 and (index != 1 or
                request["sequence"] == frames[1]["sequence"] + 1), f"{role}: non-adjacent {mode} exchange")
    return records(requests), records(replies)


def _verify_snapshot(row: dict, height: int, tip: str) -> None:
    require(isinstance(row, dict) and set(row) == {"eventOrder", "state", "snapshots"}
            and type(row["eventOrder"]) is int and row["eventOrder"] >= 0,
            "snapshot consistency: comparison receipt fields are not canonical")
    state = row["state"]
    require(isinstance(state, dict) and state.get("era") in HISTORICAL_SNAPSHOT_ERAS,
            "snapshot consistency: state is not a NU6.3 or NU7 historical snapshot")
    require(all(field in state for field in HISTORICAL_IDENTITY_FIELDS),
            "snapshot consistency: scalar state omits a canonical identity field")
    require(type(state["height"]) is int and state["height"] == height and state["tip"] == tip,
            "snapshot consistency: scalar state disagrees with the selected height or tip")
    chain_work = state["chainWork"]
    require(type(chain_work) is str and chain_work and len(chain_work) <= 128
            and all(character in "0123456789" for character in chain_work)
            and (chain_work == "0" or not chain_work.startswith("0")),
            "snapshot consistency: scalar state has noncanonical chain work")
    require(type(state["deferredValueBalance"]) is int and state["deferredValueBalance"] >= 0
            and type(state["nsmValueBalance"]) is int and state["nsmValueBalance"] >= 0
            and type(state["ironwoodLeafCount"]) is int and state["ironwoodLeafCount"] >= 0
            and type(state["ironwoodValueBalance"]) is int and state["ironwoodValueBalance"] >= 0,
            "snapshot consistency: scalar state has noncanonical monetary or Ironwood values")
    ironwood_root = state["ironwoodRoot"]
    require(type(ironwood_root) is str and len(ironwood_root) == 64
            and all(character in "0123456789abcdefABCDEF" for character in ironwood_root),
            "snapshot consistency: scalar state has a noncanonical Ironwood root")
    snapshots = row["snapshots"]
    require(isinstance(snapshots, list) and len(snapshots) == len(HISTORICAL_SNAPSHOT_SOURCES)
            and [item.get("source") if isinstance(item, dict) else None for item in snapshots]
            == list(HISTORICAL_SNAPSHOT_SOURCES),
            "snapshot consistency: expected one ordered candidate and canopy reference")
    receipts = {}
    for source, item in zip(HISTORICAL_SNAPSHOT_SOURCES, snapshots, strict=True):
        require(set(item) == {"source", "snapshot"} and isinstance(item["snapshot"], dict),
                f"snapshot consistency: {source} receipt wrapper is not canonical")
        receipt = item["snapshot"]
        require(set(receipt) == SNAPSHOT_RECEIPT_FIELDS,
                f"snapshot consistency: {source} receipt fields are not canonical")
        identity_receipt = receipt["identity"]
        require(isinstance(identity_receipt, dict) and set(identity_receipt) == set(HISTORICAL_IDENTITY_FIELDS),
                f"snapshot consistency: {source} identity fields are not canonical")
        require(all(type(identity_receipt[field]) is type(state[field])
                    and identity_receipt[field] == state[field] for field in HISTORICAL_IDENTITY_FIELDS),
                f"snapshot consistency: {source} identity disagrees with the scalar state")
        components = receipt["componentSha256"]
        require(isinstance(components, list) and len(components) == len(HISTORICAL_SNAPSHOT_COMPONENTS)
                and all(isinstance(component, dict) and set(component) == {"component", "sha256"}
                        for component in components)
                and [component["component"] for component in components] == list(HISTORICAL_SNAPSHOT_COMPONENTS),
                f"snapshot consistency: {source} components are not the canonical historical inventory and order")
        require(all(type(component["sha256"]) is str and len(component["sha256"]) == 64
                    and all(character in "0123456789abcdef" for character in component["sha256"])
                    for component in components),
                f"snapshot consistency: {source} component digest is not canonical")
        counts = receipt["counts"]
        require(isinstance(counts, list) and len(counts) == len(HISTORICAL_SNAPSHOT_COMPONENTS)
                and all(type(count) is int and count >= 0 for count in counts),
                f"snapshot consistency: {source} component counts do not match the canonical inventory")
        require(counts[0] == min(height + 1, HISTORICAL_HEADER_CACHE_CAPACITY) and counts[7] == height + 1,
                f"snapshot consistency: {source} header or prefix count disagrees with the height")
        require(all(type(receipt[field]) is str and len(receipt[field]) == 64
                    and all(character in "0123456789abcdef" for character in receipt[field])
                    for field in ("stateSha256", "completionSha256"))
                and type(receipt["bytes"]) is int and receipt["bytes"] > 0,
                f"snapshot consistency: {source} whole receipt digest or byte count is not canonical")
        receipts[source] = receipt
    candidate, reference = (receipts[source] for source in HISTORICAL_SNAPSHOT_SOURCES)
    require(candidate["identity"] == reference["identity"],
            "snapshot consistency: candidate and canopy reference identities differ")
    # The runner's ordered files and complete-state comparison make these
    # captured receipt fields directly comparable.  Equality here does not
    # recompute omitted state bytes or cryptographic verification.
    for name, candidate_component, reference_component, candidate_count, reference_count in zip(
            HISTORICAL_SNAPSHOT_COMPONENTS, candidate["componentSha256"], reference["componentSha256"],
            candidate["counts"], reference["counts"], strict=True):
        require(candidate_component["sha256"] == reference_component["sha256"],
                f"snapshot consistency: {name} digest differs between candidate and canopy reference")
        require(candidate_count == reference_count,
                f"snapshot consistency: {name} count differs between candidate and canopy reference")
    for field in COMPARABLE_WHOLE_RECEIPTS:
        require(candidate[field] == reference[field],
                f"snapshot consistency: {field} differs between candidate and canopy reference")


def verify(root: Path, expected: str, *, provider: Path | None = None, mutant_provider: Path | None = None) -> None:
    entries = list(root.rglob("*"))
    require(not any(path.is_symlink() for path in entries) and
            {path.relative_to(root).as_posix() for path in entries if path.is_file()} == FILES | {"manifest.json"},
            "capsule file inventory changed")
    require(sha256(root / "manifest.json") == expected, "capsule manifest SHA-256 differs from the selected digest")
    manifest = _json(root / "manifest.json")
    require(manifest["schemaVersion"] == 1 and manifest["profileId"] == PROFILE
            and manifest["files"] == {name: _file(root / name) for name in FILES}, "capsule file identities changed")
    contract = read_contract(ROOT / "requirements/current-contract.json")["digest"]
    require(manifest["sourceSha256"] == source_closure(ROOT) and manifest["contractSha256"] == contract,
            "capsule was exported for a different source closure or contract")
    profile = root / "profile.json"
    profile_hash = sha256(profile)
    require(profile_hash == manifest["profileSha256"] == sha256(ROOT / f"profiles/{PROFILE}.json"), "wrong capsule profile")
    prefix_path = root / "corpus/prefix.index.jsonl"
    prefix = prefix_path.read_bytes()
    index = records(prefix)
    require([row["height"] for row in index] == list(range(480)) and
            hash_bytes(b"".join(prefix.splitlines(keepends=True)[:420])).hexdigest() == PREFIX_INDEX_SHA256,
            "capsule changes the retained H0–419 index")
    corpus = json.loads((root / "corpus/manifest.json").read_bytes())
    controls_path = root / "corpus/controls.index.jsonl"
    require(corpus["profileSha256"] == profile_hash and corpus["indexSha256"] == sha256(prefix_path)
            and corpus["controlsSha256"] == sha256(controls_path) and (corpus["firstHeight"], corpus["lastHeight"]) == (0, 479),
            "capsule corpus manifest differs from its profile and indexes")
    controls = {row["name"]: row for row in records(controls_path.read_bytes())}
    data = _json(root / "observations.json")
    require(data["cases"].keys() == CASES.keys() and data["contexts"].keys() == {str(h) for h in CONTEXTS},
            "capsule omits a review witness or accepted context")
    for height in CONTEXTS:
        row = data["contexts"][str(height)]
        require(sha256(root / f"context/{height}.raw") == index[height]["rawSha256"] and row["accepted"] ==
                {"schemaVersion": 2, "outcome": "accepted", "height": height, "blockHash": index[height]["blockHash"]},
                f"wrong accepted H{height} context")
        _verify_snapshot(row["snapshot"], height, index[height]["blockHash"])
    projections, receipts = {}, {}
    for role, (height, kind, control) in CASES.items():
        row = data["cases"][role]
        parent = index[height - 1]["blockHash"]
        entry = controls[control] if control else index[height]
        expected_hash = entry["rawSha256"]
        raw = (root / f"cases/{role}/block.raw").read_bytes()
        require(hash_bytes(raw).hexdigest() == expected_hash, f"{role}: raw block differs from the selected index")
        (project, execute, close), (projected, executed, closed) = _exchange(root, role, "native")
        block = projections[role] = projected["block"]
        jobs = execute["jobs"]
        work = receipts[role] = executed["receipts"]
        require(project == {"schemaVersion": 2, "command": "project", "rawBlock": raw.hex()}
                and projected["outcome"] == executed["outcome"] == "ok" and execute["command"] == "execute"
                and close == {"schemaVersion": 2, "command": "close"} and closed == {"schemaVersion": 2, "outcome": "closed"}
                and block["rawSha256"] == expected_hash and block["parentHash"] == parent
                and [part["job"] for part in work] == jobs[:len(work)]
                and all((j["height"], j["blockHash"], j["parentHash"], j["rawSha256"], j["profileSha256"]) ==
                        (height, block["hash"], parent, expected_hash, profile_hash) for j in jobs),
                f"{role}: raw projection or ordered job context changed")
        (prepare, finalize), (prepared, final) = _exchange(root, role, "worker")
        require(prepare == {"schemaVersion": 2, "command": "prepare", "block": block, "receivedAt": corpus["receivedAt"]}
                and prepared["outcome"] == "prepared" and prepared["jobs"] == jobs
                and finalize == {"schemaVersion": 2, "command": "finalize", "receipts": work}
                and row["candidate"]["response"] == final, f"{role}: worker did not prepare and finalize the exact raw-bound plan")
        target = _one((item for item in work if (item["job"]["kind"], item["job"]["txIndex"]) == (kind, 1)), role)
        if control:
            parent_snapshot = data["contexts"][str(height - 1)]["snapshot"]
            comparison = row["comparison"]
            before, after = comparison["before"], comparison["after"]
            repair = data["cases"][role.replace("proof", "repair")]
            for snapshot in (before, after):
                _verify_snapshot(snapshot, height - 1, parent)
            require(entry["parentHash"] == parent and entry["parentHeight"] == height - 1
                    and before["state"] == after["state"] == parent_snapshot["state"]
                    and before["snapshots"] == after["snapshots"] == parent_snapshot["snapshots"]
                    and parent_snapshot["eventOrder"] < before["eventOrder"] < row["eventOrder"]
                    < after["eventOrder"] < repair["eventOrder"],
                    f"{role}: failure did not preserve both complete accepted states before original repair")
            code = "ironwood" if kind == 15 else "sapling"
            require(final == {"schemaVersion": 2, "outcome": "rejected", "stage": "finalize", "reasonCode": "native_invalid"}
                    and row["reference"] == {"outcome": "rejected", "stage": "commit", "reasonCode": "zebra_rejected"}
                    and work[-1] == target and target["ok"] is False and target["code"] == code
                    and all(item["ok"] is True and item["code"] == "ok" for item in work[:-1]),
                    f"{role}: incorrect first native failure")
        else:
            _verify_snapshot(row["comparison"]["accepted"], height, block["hash"])
            require(block["hash"] == entry["blockHash"] and len(work) == len(jobs)
                    and all(item["ok"] is True and item["code"] == "ok" for item in work)
                    and row["reference"]["outcome"] == "accepted"
                    and final == {"schemaVersion": 2, "outcome": "accepted", "height": height, "blockHash": block["hash"]},
                    f"{role}: genuine original did not finalize at both boundaries")
            want_spends, want_proofs = {
                "mixed-repair": (1, 1), "sapling-output-only": (0, 2), "sapling-repair": (1, 3),
            }[role]
            require((target["proofs"], target["spendSignatures"], target["bindingSignatures"]) == (want_proofs, want_spends, 1),
                    f"{role}: missing required authorization work")
    tx = {role: block["transactions"][1] for role, block in projections.items()}
    output, good, bad = (tx[f"sapling-{role}"] for role in ("output-only", "repair", "proof"))
    root_at = lambda h: data["contexts"][str(h)]["snapshot"]["state"]["saplingRoot"]
    require(all(item["version"] == 6 and item["consensusBranchId"] == BRANCH for item in tx.values())
            and not output["saplingSpends"] and len(output["saplingCommitments"]) == 2
            and len(good["saplingSpends"]) == len(bad["saplingSpends"]) == 1 and len(good["saplingCommitments"]) == 2
            and good["hash"] == bad["hash"] and good["authDigest"] != bad["authDigest"]
            and good["saplingSpends"][0]["anchor"] == root_at(428) == root_at(426)
            and good == {**bad, "authDigest": good["authDigest"], "saplingSpends": good["saplingSpends"]}
            and good["saplingSpends"][0]["nullifier"] == bad["saplingSpends"][0]["nullifier"]
            and bad["saplingSpends"][0]["anchor"] == root_at(425) != root_at(428),
            "missing distinct known Sapling anchors, genuine spend, or same-TXID authorization change")
    mixed_good, mixed_bad = tx["mixed-repair"], tx["mixed-proof"]
    orchard = _one((item for item in receipts["mixed-proof"][:-1] if item["job"]["kind"] == 11
                    and item["job"]["txIndex"] == 1), "earlier Orchard authorization")
    require(mixed_good == {**mixed_bad, "authDigest": mixed_good["authDigest"]}
            and mixed_good["authDigest"] != mixed_bad["authDigest"] and mixed_bad["ironwood"]["proofLength"] == 4992
            and (orchard["proofs"], orchard["spendSignatures"], orchard["bindingSignatures"]) == (1, 2, 1),
            "mixed control changed effects or did not verify genuine Orchard before Ironwood")
    experiment = IRONWOOD_WHOLE_BUNDLE
    require(manifest["mutation"]["id"] == experiment.id and manifest["mutation"]["direction"] == REJECT_TO_ACCEPT,
            "capsule omits the reverse native direction")
    before = (ROOT / experiment.edit.path).read_text()
    after = apply_rust_edit(before, experiment.edit)
    patch = "".join(unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                f"a/{experiment.edit.path}", f"b/{experiment.edit.path}"))
    require((root / "mutation/patch.diff").read_text() == patch, "wrong whole-bundle mutation patch")
    wire = (root / "cases/mixed-proof/native.stdin.jsonl").read_bytes()
    original = records((root / "cases/mixed-proof/native.stdout.jsonl").read_bytes())
    baseline, mutant, postflight = (records((root / f"mutation/{key}.jsonl").read_bytes())
                                    for key in ("baseline", "candidate", "postflight"))
    index_failed = len(receipts["mixed-proof"]) - 1
    bad_job = receipts["mixed-proof"][-1]["job"]
    repaired = _one((item for item in receipts["mixed-repair"] if item["job"]["kind"] == 15), "healthy Ironwood receipt")
    changed = mutant[1]["receipts"]
    require(baseline == original == postflight and len(mutant) == 3 and mutant[0] == original[0] and mutant[2] == original[2]
            and mutant[1]["outcome"] == "ok" and changed[:index_failed] == receipts["mixed-proof"][:index_failed]
            and changed[index_failed] == {**repaired, "job": bad_job}
            and all(item["ok"] is True and item["code"] == "ok" for item in changed)
            and [item["job"] for item in changed] == records(wire)[1]["jobs"], "mutation did not reverse only the bound first failure")
    for name, binary, want in (("baseline", provider, baseline), ("mutant", mutant_provider, mutant)):
        if binary is not None:
            program = identity(binary, executable=True)
            require(program["sha256"] == manifest["mutation"][f"{name}ProviderSha256"], f"wrong {name} provider identity")
            result = subprocess.run([program["path"], "--primitives", "--profile", str(profile), "--prefix-index", str(prefix_path)],
                                    input=wire, capture_output=True, timeout=120, check=True)
            require(records(result.stdout) == want, f"{name} provider did not reproduce the frozen exchange")


def _framed_exchange(requests: bytes, replies: bytes, frames: object, label: str) -> tuple[list, list]:
    sent, received = records(requests), records(replies)
    require(isinstance(frames, list) and len(sent) == len(received) and len(frames) == 2 * len(sent)
            and sent, f"{label}: exchange is empty or truncated")
    offsets = {"request": 0, "response": 0}
    payloads = {"request": requests.splitlines(), "response": replies.splitlines()}
    positions = {"request": 0, "response": 0}
    for sequence, frame in enumerate(frames, 1):
        direction = "request" if sequence % 2 else "response"
        require(isinstance(frame, dict) and set(frame) == {"direction", "sequence", "offset", "bytes", "sha256"}
                and frame["direction"] == direction and frame["sequence"] == sequence
                and frame["offset"] == offsets[direction],
                f"{label}: frame order is not canonical")
        payload = payloads[direction][positions[direction]]
        require(frame["bytes"] == len(payload) and frame["sha256"] == hash_bytes(payload).hexdigest(),
                f"{label}: frame does not bind its original bytes")
        positions[direction] += 1
        offsets[direction] += len(payload) + 1
    return sent, received


def _nu7_exchange(root: Path, role: str, mode: str) -> tuple[list, list]:
    base = root / f"cases/{role}"
    requests = (base / f"{mode}.stdin.jsonl").read_bytes()
    replies = (base / f"{mode}.stdout.jsonl").read_bytes()
    frames = json.loads((base / f"{mode}.frames.json").read_bytes())
    return _framed_exchange(requests, replies, frames, f"{role}: {mode}")


def _verify_nu7_comparisons(role: str, case: dict) -> None:
    original = case["original"]
    comparisons = case["comparisons"]
    accepted = role in {"activation", "reissuance", "repair"}
    expected_labels = ["accepted"] if accepted else ["before", "after"]
    require(isinstance(comparisons, list) and [row.get("label") if isinstance(row, dict) else None for row in comparisons]
            == expected_labels and all(set(row) == {"label", "snapshot"} for row in comparisons),
            f"{role}: selected state comparisons are not canonical")
    if accepted:
        require(type(original["blockHash"]) is str, f"{role}: accepted selected block has no exact identity")
        _nu7_snapshot(comparisons[0]["snapshot"], original["height"], original["blockHash"])
        return
    before, after = (row["snapshot"] for row in comparisons)
    _nu7_snapshot(before, original["height"] - 1, original["parentHash"])
    _nu7_snapshot(after, original["height"] - 1, original["parentHash"])
    require(before["state"] == after["state"] and before["snapshots"] == after["snapshots"]
            and before["storedNsmValueBalances"] == after["storedNsmValueBalances"]
            and before["eventOrder"] < case["eventOrder"] < after["eventOrder"],
            f"{role}: selected rejection did not preserve the full NU7 state")


def _verify_nu7_case(root: Path, role: str, profile: dict, selection: dict) -> None:
    case = _json(root / f"cases/{role}.json")
    fields = {"schemaVersion", "role", "profile", "eventOrder", "eventKind", "referenceCommit",
              "original", "candidate", "reference", "comparisons"}
    if role == "repair":
        fields.add("fundingPayment")
    require(set(case) == fields and case["schemaVersion"] == NU7_SCHEMA_VERSION and case["role"] == role
            and case["profile"] == {"profileId": profile["profileId"], "profileSha256": profile["profileSha256"]}
            and type(case["eventOrder"]) is int and case["eventOrder"] >= 0
            and type(case["referenceCommit"]) is bool,
            f"{role}: selected case fields are not canonical")
    expected_kind = {
        "activation": "block", "reissuance": "block", "fee": "consensus_control",
        "reject": "consensus_control", "funding": "consensus_control", "repair": "nu7_control_repair",
    }[role]
    require(case["eventKind"] == expected_kind, f"{role}: selected event kind changed")
    original = case["original"]
    require(isinstance(original, dict) and set(original) == {"height", "parentHash", "blockHash", "rawSha256", "bytes"}
            and type(original["height"]) is int and original["height"] > 0 and type(original["bytes"]) is int
            and original["bytes"] > 0,
            f"{role}: selected original binding is not canonical")
    _hex(original["rawSha256"], f"{role}: selected raw SHA-256")
    _hex(original["parentHash"], f"{role}: selected parentHash")
    require(original["blockHash"] is None or _hex(original["blockHash"], f"{role}: selected blockHash"),
            f"{role}: selected block hash is not canonical")
    require(selection == {"profile": NU7_CASE_PROFILES[role], "eventOrder": case["eventOrder"],
                          "height": original["height"], "parentHash": original["parentHash"],
                          "blockHash": original["blockHash"], "rawSha256": original["rawSha256"]},
            f"{role}: selected index differs from the case binding")
    raw = (root / f"cases/{role}.raw").read_bytes()
    require(len(raw) == original["bytes"] and hash_bytes(raw).hexdigest() == original["rawSha256"],
            f"{role}: original raw bytes differ from the selected binding")
    candidate = case["candidate"]
    reference = case["reference"]
    require(isinstance(candidate, dict) and set(candidate) == {"response", "receipts"}
            and isinstance(candidate["response"], dict) and isinstance(candidate["receipts"], list)
            and isinstance(reference, dict) and set(reference) == {"source", "response"}
            and reference["source"] == NU7_SOURCE and isinstance(reference["response"], dict),
            f"{role}: candidate or Zebra source receipt is not canonical")
    accepted = role in {"activation", "reissuance", "repair"}
    outcome = "accepted" if accepted else "rejected"
    require(candidate["response"].get("outcome") == reference["response"].get("outcome") == outcome,
            f"{role}: candidate and Zebra outcomes do not prove the selected claim")
    require(case["referenceCommit"] is accepted, f"{role}: Zebra did not use the selected commit or proposal route")
    if not accepted:
        stage, reason = {"fee": ("prepare", "subsidy"), "reject": ("finalize", "native_invalid"),
                         "funding": ("finalize", "funding")}[role]
        require((candidate["response"].get("stage"), candidate["response"].get("reasonCode")) == (stage, reason),
                f"{role}: candidate did not reach the selected rejection stage")
    if role in NU7_NATIVE_ROLES:
        native_sent, native_received = _nu7_exchange(root, role, "native")
        require(len(native_sent) == 2 and native_sent[0] == {
                    "schemaVersion": 2, "command": "project", "rawBlock": raw.hex()}
                and native_received[0].get("outcome") == "ok" and isinstance(native_received[0].get("block"), dict)
                and native_sent[1].get("schemaVersion") == 2 and native_sent[1].get("command") == "execute"
                and isinstance(native_sent[1].get("jobs"), list) and native_received[1].get("outcome") == "ok"
                and native_received[1].get("receipts") == candidate["receipts"],
                f"{role}: native exchange does not reproduce the selected receipts")
        block, jobs = native_received[0]["block"], native_sent[1]["jobs"]
        require(all(isinstance(job, dict) and (job.get("height"), job.get("parentHash"), job.get("rawSha256"),
                                                job.get("profileSha256")) ==
                    (original["height"], original["parentHash"], original["rawSha256"], profile["profileSha256"])
                    for job in jobs),
                f"{role}: native jobs are not bound to the selected profile and raw context")
        receipts = candidate["receipts"]
        require(jobs and 0 < len(receipts) <= len(jobs)
                and all(isinstance(receipt, dict) and receipt.get("job") == job
                        for receipt, job in zip(receipts, jobs)),
                f"{role}: primitive receipts do not reproduce the ordered job prefix")
        if role != "reject":
            require(len(receipts) == len(jobs)
                    and all(receipt.get("ok") is True and receipt.get("code") == "ok" for receipt in receipts),
                    f"{role}: native work did not complete before the worker outcome")
        worker_sent, worker_received = _nu7_exchange(root, role, "worker")
        require(len(worker_sent) == 2 and worker_sent[0].get("schemaVersion") == 2
                and worker_sent[0].get("command") == "prepare" and worker_sent[0].get("block") == block
                and worker_received[0].get("outcome") == "prepared" and worker_received[0].get("jobs") == jobs
                and worker_sent[1] == {"schemaVersion": 2, "command": "finalize", "receipts": candidate["receipts"]}
                and worker_received[1] == candidate["response"],
                f"{role}: worker exchange does not finalize the exact native receipts")
    else:
        require(candidate["receipts"] == [], f"{role}: pre-native rejection claimed primitive receipts")
        worker_sent, worker_received = _nu7_exchange(root, role, "worker")
        require(len(worker_sent) == len(worker_received) == 1 and worker_sent[0].get("schemaVersion") == 2
                and worker_sent[0].get("command") == "prepare" and isinstance(worker_sent[0].get("block"), dict)
                and worker_sent[0]["block"].get("rawSha256") == original["rawSha256"]
                and worker_received[0] == candidate["response"] and worker_received[0].get("outcome") == "rejected"
                and "jobs" not in worker_received[0],
                f"{role}: worker pre-native rejection is not the exact selected response")
        block, jobs = worker_sent[0]["block"], []
    require(block.get("rawSha256") == original["rawSha256"] and block.get("parentHash") == original["parentHash"]
            and (original["blockHash"] is None or block.get("hash") == original["blockHash"]),
            f"{role}: raw projection changed its selected context")
    if role == "repair":
        payment = case["fundingPayment"]
        allowed = {"height", "scriptPubKey", "value", "recipientIndex"}
        require(isinstance(payment, dict) and set(payment) <= allowed
                and {"height", "scriptPubKey", "value"} <= set(payment)
                and payment["height"] == original["height"] and type(payment["value"]) is int and payment["value"] > 0
                and type(payment["scriptPubKey"]) is str and len(payment["scriptPubKey"]) == 50
                and payment["scriptPubKey"].startswith("76a914") and payment["scriptPubKey"].endswith("88ac")
                and ("recipientIndex" not in payment or type(payment["recipientIndex"]) is int and payment["recipientIndex"] >= 0),
                "repair: funding payment claim is not a canonical direct recipient")
        outputs = block.get("transactions", [{}])[0].get("outputs") if isinstance(block.get("transactions"), list) else None
        require(isinstance(outputs, list) and sum(output.get("scriptPubKey") == payment["scriptPubKey"]
                and output.get("value") == payment["value"] for output in outputs if isinstance(output, dict)) == 1,
                "repair: raw-bound healthy block lacks exactly one selected funding payment")
    reference_sent, reference_received = _nu7_exchange(root, role, "reference")
    require(reference_sent == [{"schemaVersion": 2, "command": "validate", "rawBlock": raw.hex(),
                                "commit": case["referenceCommit"]}]
            and reference_received == [reference["response"]],
            f"{role}: Zebra exchange does not validate the selected original bytes")
    _verify_nu7_comparisons(role, case)


def _portable_file(row: object, label: str) -> None:
    require(isinstance(row, dict) and set(row) == {"bytes", "sha256"}
            and type(row["bytes"]) is int and row["bytes"] > 0,
            f"{label}: portable file identity is not canonical")
    _hex(row["sha256"], f"{label}: portable file SHA-256")


def _verify_nu7_native_mutation(root: Path, profile: dict, selection: dict) -> None:
    experiment = NU7_NATIVE_MUTATION
    receipt = _json(root / "mutation/receipt.json")
    fields = {"schemaVersion", "id", "direction", "profile", "sourceFile", "programs", "raw", "selectedJob",
              "targetIndex", "expectedReceipt", "expectedMutantReceipt", "patch", "changes",
              "baselineRustSha256", "mutantRustSha256"}
    require(set(receipt) == fields and receipt["schemaVersion"] == NU7_SCHEMA_VERSION
            and receipt["id"] == experiment.id and receipt["direction"] == REJECT_TO_ACCEPT
            and receipt["profile"] == {"profileId": profile["profileId"], "profileSha256": profile["profileSha256"]},
            "NU7 native mutation receipt is not canonical")
    source = receipt["sourceFile"]
    require(isinstance(source, dict) and set(source) == {"path", "bytes", "sha256"}
            and source["path"] == experiment.edit.path and _file(ROOT / source["path"]) == {
                "bytes": source["bytes"], "sha256": source["sha256"]},
            "NU7 native mutation source binding changed")
    programs = receipt["programs"]
    require(isinstance(programs, dict) and set(programs) == {"baseline", "mutant"},
            "NU7 native mutation provider inventory changed")
    for name in programs:
        _portable_file(programs[name], f"NU7 native mutation {name} provider")
    require(programs["baseline"]["sha256"] != programs["mutant"]["sha256"],
            "NU7 native mutation did not compile a distinct provider")
    raw = (root / "cases/reject.raw").read_bytes()
    require(receipt["raw"] == {"bytes": len(raw), "sha256": hash_bytes(raw).hexdigest()}
            and selection == {"id": experiment.id, "profile": "primary", "height": experiment.height,
                              "rawSha256": receipt["raw"]["sha256"], "targetIndex": experiment.control_receipt_index},
            "NU7 native mutation selection is not bound to the raw rejection")
    source_text = (ROOT / experiment.edit.path).read_text()
    mutated_text = apply_rust_edit(source_text, experiment.edit)
    patch = "".join(unified_diff(source_text.splitlines(keepends=True), mutated_text.splitlines(keepends=True),
                                 f"a/{experiment.edit.path}", f"b/{experiment.edit.path}"))
    require((root / "mutation/patch.diff").read_text() == patch and receipt["patch"] == _file(root / "mutation/patch.diff")
            and receipt["changes"] == [{"path": experiment.edit.path, "before": _file(ROOT / experiment.edit.path)["sha256"],
                                        "after": hash_bytes(mutated_text.encode()).hexdigest()}],
            "NU7 native mutation patch does not match its bound source")
    _hex(receipt["baselineRustSha256"], "NU7 native mutation baseline Rust")
    _hex(receipt["mutantRustSha256"], "NU7 native mutation mutant Rust")
    job = receipt["selectedJob"]
    target_index = experiment.control_receipt_index
    require(target_index is not None and receipt["targetIndex"] == target_index and isinstance(job, dict)
            and (job.get("height"), job.get("kind"), job.get("txIndex"), job.get("rawSha256"),
                 job.get("profileSha256")) == (experiment.height, experiment.kind, experiment.tx_index,
                                                receipt["raw"]["sha256"], profile["profileSha256"]),
            "NU7 native mutation did not select H482 tx2")
    sent, original = _framed_exchange((root / "mutation/wire.stdin.jsonl").read_bytes(),
                                      (root / "mutation/original.stdout.jsonl").read_bytes(),
                                      json.loads((root / "mutation/original.frames.json").read_bytes()),
                                      "NU7 native mutation original")
    reject_sent, reject_received = _nu7_exchange(root, "reject", "native")
    require(len(sent) == len(original) == 3 and sent[:2] == reject_sent and original[:2] == reject_received
            and sent[2] == {"schemaVersion": 2, "command": "close"}
            and original[2] == {"schemaVersion": 2, "outcome": "closed"},
            "NU7 native mutation original exchange changed its raw request or response order")
    block, jobs = original[0]["block"], sent[1]["jobs"]
    transactions = block.get("transactions") if isinstance(block, dict) else None
    require(isinstance(jobs, list) and len(jobs) > target_index and jobs[target_index] == job
            and isinstance(transactions, list) and len(transactions) > experiment.tx_index
            and transactions[experiment.tx_index].get("version") == 5
            and transactions[experiment.tx_index].get("consensusBranchId") == 0x77190AD9
            and isinstance(transactions[experiment.tx_index].get("inputs"), list)
            and len(transactions[experiment.tx_index]["inputs"]) == 1,
            "NU7 native mutation lacks the exact V5 old-branch script witness")
    baseline, candidate, postflight = (
        records((root / f"mutation/{name}.stdout.jsonl").read_bytes())
        for name in ("baseline", "candidate", "postflight"))
    require(baseline == original == postflight and len(candidate) == 3
            and candidate[0] == baseline[0] and candidate[2] == baseline[2]
            and baseline[1].get("outcome") == candidate[1].get("outcome") == "ok",
            "NU7 native mutation provider response ordering changed")
    failed = baseline[1].get("receipts")
    repaired = candidate[1].get("receipts")
    require(isinstance(failed, list) and isinstance(repaired, list) and len(failed) == target_index + 1
            and [item.get("job") if isinstance(item, dict) else None for item in failed] == jobs[:len(failed)]
            and all(item.get("ok") is True and item.get("code") == "ok" for item in failed[:target_index])
            and failed[target_index] == receipt["expectedReceipt"]
            and failed[target_index].get("ok") is False and failed[target_index].get("code") == experiment.failure_code
            and len(repaired) == len(jobs) and [item.get("job") if isinstance(item, dict) else None for item in repaired] == jobs
            and repaired[:target_index] == failed[:target_index] and repaired[target_index] == receipt["expectedMutantReceipt"]
            and repaired[target_index].get("ok") is True and repaired[target_index].get("code") == "ok"
            and all(item.get("ok") is True and item.get("code") == "ok" for item in repaired),
            "NU7 native mutation did not change only H482 tx2/job4 from rejection to success")


def verify_nu7(root: Path, expected: str) -> None:
    entries = list(root.rglob("*"))
    require(not any(path.is_symlink() for path in entries)
            and {path.relative_to(root).as_posix() for path in entries if path.is_file()} == NU7_FILES | {"manifest.json"},
            "NU7 capsule file inventory changed")
    require(sha256(root / "manifest.json") == expected, "NU7 capsule manifest SHA-256 differs from the selected digest")
    manifest = _json(root / "manifest.json")
    require(set(manifest) == {"schemaVersion", "profiles", "sourceSha256", "contractSha256", "scope", "origins", "files"}
            and manifest["schemaVersion"] == NU7_SCHEMA_VERSION
            and manifest["files"] == {name: _file(root / name) for name in NU7_FILES}
            and manifest["sourceSha256"] == source_closure(ROOT)
            and manifest["contractSha256"] == read_contract(ROOT / "requirements/current-contract.json")["digest"]
            and isinstance(manifest["scope"], str) and manifest["scope"]
            and isinstance(manifest["origins"], dict) and set(manifest["origins"]) == {
                "boundedObservationSha256", "primaryEventsSha256", "fundingEventsSha256",
                "adversarialCampaignSha256", "nativeMutationReportSha256",
            }
            and all(_hex(value, "NU7 capsule origin") for value in manifest["origins"].values()),
            "NU7 capsule manifest is not bound to this source and contract")
    profiles = {}
    for role, profile_id in NU7_PROFILE_ROLES.items():
        path = root / f"profiles/{role}.json"
        profile = json.loads(path.read_bytes())
        identity_row = {"profileId": profile_id, **_file(path)}
        require(isinstance(profile, dict) and profile.get("profileId") == profile_id
                and manifest["profiles"].get(role) == identity_row
                and _file(ROOT / f"profiles/{profile_id}.json") == _file(path),
                f"{role}: capsule profile is not the exact configured profile identity")
        profiles[role] = {"profileId": profile_id, "profileSha256": identity_row["sha256"]}
    require(set(manifest["profiles"]) == set(NU7_PROFILE_ROLES), "NU7 capsule profile inventory changed")
    selection = _json(root / "selection.json")
    require(set(selection) == {"schemaVersion", "profiles", "cases", "nativeMutation", "publicParameterLedger"}
            and selection["schemaVersion"] == NU7_SCHEMA_VERSION and selection["profiles"] == NU7_PROFILE_ROLES
            and isinstance(selection["publicParameterLedger"], dict) and selection["publicParameterLedger"]
            and isinstance(selection["cases"], dict) and set(selection["cases"]) == set(NU7_CASE_ROLES),
            "NU7 capsule selection is not canonical")
    for role in NU7_CASE_ROLES:
        _verify_nu7_case(root, role, profiles[NU7_CASE_PROFILES[role]], selection["cases"][role])
    _verify_nu7_native_mutation(root, profiles["primary"], selection["nativeMutation"])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    produce = sub.add_parser("export")
    produce.add_argument("observations", type=Path)
    produce.add_argument("capsule", type=Path)
    inspect = sub.add_parser("verify")
    inspect.add_argument("capsule", type=Path)
    inspect.add_argument("--expected-manifest-sha256", required=True)
    inspect.add_argument("--provider", type=Path)
    inspect.add_argument("--mutant-provider", type=Path)
    nu7_produce = sub.add_parser("export-nu7")
    nu7_produce.add_argument("observations", type=Path)
    nu7_produce.add_argument("capsule", type=Path)
    nu7_inspect = sub.add_parser("verify-nu7")
    nu7_inspect.add_argument("capsule", type=Path)
    nu7_inspect.add_argument("--expected-manifest-sha256", required=True)
    args = parser.parse_args()
    try:
        if args.command == "export":
            print(f"portable capsule manifest SHA-256: {export(args.observations, args.capsule)}")
        elif args.command == "verify":
            verify(args.capsule, args.expected_manifest_sha256, provider=args.provider, mutant_provider=args.mutant_provider)
            print("NU6.3 witness capsule verified")
        elif args.command == "export-nu7":
            print(f"portable NU7 capsule manifest SHA-256: {export_nu7(args.observations, args.capsule)}")
        else:
            verify_nu7(args.capsule, args.expected_manifest_sha256)
            print("NU7 selected witness capsule verified")
        return 0
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        print(f"capsule: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
