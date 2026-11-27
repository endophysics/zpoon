#!/usr/bin/env python3
"""Export and verify the small, derived NU6.3 review witness capsule."""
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
from historical_native_mutation import IRONWOOD_WHOLE_BUNDLE, REJECT_TO_ACCEPT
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

# Mirrors validation-runner/src/historical_io.rs.  The capsule only supports
# the active NU6.3 receipt schema, whose component serialization is ordered.
NU63_SNAPSHOT_SOURCES = ("candidate", "canopy-reference")
NU63_SNAPSHOT_COMPONENTS = (
    "headers", "utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors",
    "saplingNullifiers", "historyPeaks", "prefix",
    "orchardAnchors", "orchardNullifiers", "ironwoodAnchors", "ironwoodNullifiers",
)
NU63_IDENTITY_FIELDS = (
    "height", "tip", "chainWork", "deferredValueBalance",
    "ironwoodRoot", "ironwoodLeafCount", "ironwoodValueBalance",
)
SNAPSHOT_RECEIPT_FIELDS = {
    "identity", "stateSha256", "completionSha256", "componentSha256", "counts", "bytes",
}
COMPARABLE_WHOLE_RECEIPTS = ("stateSha256", "completionSha256", "bytes")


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
    require(isinstance(state, dict) and state.get("era") == "nu6_3",
            "snapshot consistency: state is not an active NU6.3 snapshot")
    require(all(field in state for field in NU63_IDENTITY_FIELDS),
            "snapshot consistency: scalar state omits a canonical identity field")
    require(type(state["height"]) is int and state["height"] == height and state["tip"] == tip,
            "snapshot consistency: scalar state disagrees with the selected height or tip")
    chain_work = state["chainWork"]
    require(type(chain_work) is str and chain_work and len(chain_work) <= 128
            and all(character in "0123456789" for character in chain_work)
            and (chain_work == "0" or not chain_work.startswith("0")),
            "snapshot consistency: scalar state has noncanonical chain work")
    require(type(state["deferredValueBalance"]) is int and state["deferredValueBalance"] >= 0
            and type(state["ironwoodLeafCount"]) is int and state["ironwoodLeafCount"] >= 0
            and type(state["ironwoodValueBalance"]) is int and state["ironwoodValueBalance"] >= 0,
            "snapshot consistency: scalar state has noncanonical monetary or Ironwood values")
    ironwood_root = state["ironwoodRoot"]
    require(type(ironwood_root) is str and len(ironwood_root) == 64
            and all(character in "0123456789abcdefABCDEF" for character in ironwood_root),
            "snapshot consistency: scalar state has a noncanonical Ironwood root")
    snapshots = row["snapshots"]
    require(isinstance(snapshots, list) and len(snapshots) == len(NU63_SNAPSHOT_SOURCES)
            and [item.get("source") if isinstance(item, dict) else None for item in snapshots]
            == list(NU63_SNAPSHOT_SOURCES),
            "snapshot consistency: expected one ordered candidate and canopy reference")
    receipts = {}
    for source, item in zip(NU63_SNAPSHOT_SOURCES, snapshots, strict=True):
        require(set(item) == {"source", "snapshot"} and isinstance(item["snapshot"], dict),
                f"snapshot consistency: {source} receipt wrapper is not canonical")
        receipt = item["snapshot"]
        require(set(receipt) == SNAPSHOT_RECEIPT_FIELDS,
                f"snapshot consistency: {source} receipt fields are not canonical")
        identity_receipt = receipt["identity"]
        require(isinstance(identity_receipt, dict) and set(identity_receipt) == set(NU63_IDENTITY_FIELDS),
                f"snapshot consistency: {source} identity fields are not canonical")
        require(all(type(identity_receipt[field]) is type(state[field])
                    and identity_receipt[field] == state[field] for field in NU63_IDENTITY_FIELDS),
                f"snapshot consistency: {source} identity disagrees with the scalar state")
        components = receipt["componentSha256"]
        require(isinstance(components, list) and len(components) == len(NU63_SNAPSHOT_COMPONENTS)
                and all(isinstance(component, dict) and set(component) == {"component", "sha256"}
                        for component in components)
                and [component["component"] for component in components] == list(NU63_SNAPSHOT_COMPONENTS),
                f"snapshot consistency: {source} components are not the canonical NU6.3 inventory and order")
        require(all(type(component["sha256"]) is str and len(component["sha256"]) == 64
                    and all(character in "0123456789abcdef" for character in component["sha256"])
                    for component in components),
                f"snapshot consistency: {source} component digest is not canonical")
        counts = receipt["counts"]
        require(isinstance(counts, list) and len(counts) == len(NU63_SNAPSHOT_COMPONENTS)
                and all(type(count) is int and count >= 0 for count in counts),
                f"snapshot consistency: {source} component counts do not match the canonical inventory")
        require(counts[0] == min(height + 1, 28) and counts[7] == height + 1,
                f"snapshot consistency: {source} header or prefix count disagrees with the height")
        require(all(type(receipt[field]) is str and len(receipt[field]) == 64
                    and all(character in "0123456789abcdef" for character in receipt[field])
                    for field in ("stateSha256", "completionSha256"))
                and type(receipt["bytes"]) is int and receipt["bytes"] > 0,
                f"snapshot consistency: {source} whole receipt digest or byte count is not canonical")
        receipts[source] = receipt
    candidate, reference = (receipts[source] for source in NU63_SNAPSHOT_SOURCES)
    require(candidate["identity"] == reference["identity"],
            "snapshot consistency: candidate and canopy reference identities differ")
    # The runner's ordered files and complete-state comparison make these
    # captured receipt fields directly comparable.  Equality here does not
    # recompute omitted state bytes or cryptographic verification.
    for name, candidate_component, reference_component, candidate_count, reference_count in zip(
            NU63_SNAPSHOT_COMPONENTS, candidate["componentSha256"], reference["componentSha256"],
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
    args = parser.parse_args()
    try:
        if args.command == "export":
            print(f"portable capsule manifest SHA-256: {export(args.observations, args.capsule)}")
        else:
            verify(args.capsule, args.expected_manifest_sha256, provider=args.provider, mutant_provider=args.mutant_provider)
            print("NU6.3 witness capsule verified")
        return 0
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        print(f"capsule: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
