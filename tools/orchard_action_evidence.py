"""Bind independent Action expectations to the fresh, checked NU6.3 route.

The original-byte reader and transparent replay supply expectations. The
native project/execute and primary Lean prepare/finalize captures supply
observations. Neither is used as the other's expected cryptographic inputs.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import tomllib
from typing import Any, TYPE_CHECKING

from historical_capture import SessionCapture, records
from historical_v5_bytes import _strict_equal
from observations import identity
from orchard_action_reference import BundleExpectation, match_receipts, read_block
from qualification import require, run_unittest_controls
from utxo_provenance_reference import Trace, read_original, replay_component, replay_original
from v6_reference import NU63_INDEX_SHA256, NU63_MANIFEST_SHA256

if TYPE_CHECKING:
    from mixed_block_context import _Stage

Json = dict[str, Any]
LANE = "configured-regtest-nu63"
_ZEBRA = "534549fe6b4c851b4785515fd03380cbea9e1a23"
_PROTOCOL = "fe4349d6a619e05226c261a9b2517c86a5fe18bf"
_PROTOCOL_SHA = "a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8"
_SDK = {"orchard": "0.16.0", "pasta_curves": "0.6.1", "halo2_proofs": "0.4.1", "reddsa": "0.6.1",
        "zcash_primitives": "0.31.0"}
_SOURCE_INVENTORY = "orchard-action-native-source-inventory"
_REVISIONS = "orchard-action-native-revision"
_AUTHORIZATION = "orchard-action-native-authorization"
_REJECTIONS = "orchard-action-native-rejection-continuation"
_CONTROLS = "orchard-action-independent-controls"
FAMILIES = frozenset({_SOURCE_INVENTORY, _REVISIONS, _AUTHORIZATION, _REJECTIONS, _CONTROLS})

# (Transaction ordinal, pool, format, logical revision, flags, balance, Action count).
_PRE, _FIXED, _POST = "insecurePreNu62", "fixedPostNu62", "postNu63"
_SOURCES = {
    407: ((1, "orchard", 5, _PRE, 3, 5_208_333, 1),),
    412: ((0, "orchard", 5, _FIXED, 2, -104_166_667, 1),),
    413: ((1, "orchard", 5, _FIXED, 3, 2_604_167, 1), (2, "orchard", 5, _FIXED, 3, 52_083_333, 1)),
    415: ((1, "orchard", 5, _FIXED, 3, 0, 2),),
    420: ((0, "ironwood", 6, _POST, 6, -156_250_000, 1),),
    422: ((1, "orchard", 5, _POST, 3, 26_041_667, 2),),
    424: ((1, "orchard", 6, _POST, 3, 17_361_111, 2), (1, "ironwood", 6, _POST, 7, -17_351_111, 1)),
}


@dataclass(frozen=True)
class _Negative:
    height: int
    name: str
    identifier: str
    target: str
    kind: int
    pool: str
    selectors: tuple


_NEGATIVES = (
    _Negative(422, "nu63-fixed-circuit-v5-orchard", "orchard-action-rejected-h422-old-circuit",
              "orchard_proof", 11, "orchard", ((1, "orchard", 5, _POST, 3, 0, 1),)),
    _Negative(424, "nu63-mixed-ironwood-proof-invalid", "orchard-action-rejected-h424-ironwood-proof",
              "ironwood_proof", 15, "ironwood", _SOURCES[424]),
)
_ORIGINAL_IDS = {height: f"orchard-action-accepted-h{height}" for height in _SOURCES}
_CONTROL_ID = "orchard-action-independent-reference-controls"
_CASE_LEVELS = {**dict.fromkeys(_ORIGINAL_IDS.values(), "genuine-native-accepted"),
                **{row.identifier: "genuine-native-rejected" for row in _NEGATIVES},
                _CONTROL_ID: "standalone-reference"}
CASE_IDS = frozenset(_CASE_LEVELS)
_CONTROL_TESTS = frozenset({
    "test_identity_coordinates_and_canonical_noncurve_fields", "test_invalid_point_and_field_encodings_separate_from_framing",
    "test_revision_and_temporary_orchard_restriction", "test_schedule_is_read_from_selected_profile",
    "test_pool_specific_flags_and_coinbase_inventory", "test_signed_balance_and_commitment_multiplicity",
    "test_exact_spans_at_distinct_occurrences", "test_anchor_digest_difference_and_resolution_order",
    "test_omission_duplicate_and_reordered_pool_jobs", "test_context_remains_exact_with_equal_transaction_bytes",
    "test_evidence_case_omission_substitution_and_relabel",
    "test_unconsumed_foreign_action_plan_is_rejected",
    "test_selected_negative_requires_same_object_observation", "test_row_key_and_shape_substitution",
    "test_repair_gap_with_paged_snapshots", "test_repair_gap_refuses_interposed_state_changes",
    "test_report_separates_and_rechecks_retained_inputs",
    "test_approved_protocol_pin_matches_selected_source", "test_protocol_pin_rejects_source_lock_and_expectation_changes",
})


def _one(values, label):
    selected = list(values)
    require(len(selected) == 1, f"{label}: expected exactly one, found {len(selected)}")
    return selected[0]


def _rows(path: Path):
    with path.open("rb") as stream:
        for line in stream:
            row, = records(line)
            yield row


def _protocol_source(root: Path) -> tuple[Json, Json]:
    from mixed_block_context import _load

    protocol_lock = root / "atlas/source/source.lock.json"
    protocol_file = root / "atlas/source/zcash-zips-source/protocol/protocol.tex"
    protocol = _load(protocol_lock, "Action protocol pin")
    protocol_artifact = identity(protocol_file)
    require(protocol["commit"] == _PROTOCOL and protocol["protocol_sha256"] == protocol_artifact["sha256"] == _PROTOCOL_SHA,
            "Action protocol source pin or content differs")
    return identity(protocol_lock), protocol_artifact


def _sealed(stage: _Stage, profile_path: Path, *, sdk_versions=_SDK, executable=identity) -> tuple[list[Json], Json]:
    from mixed_block_context import _bound, _load

    observation = stage.observation
    runtime = stage.runtime
    profile = _bound(observation, profile_path, "Action profile")
    _strict_equal(_load(profile_path, "Action profile"), stage.profile, "Action profile/setup")
    require(stage.lane == stage.profile["profileId"] == LANE
            and profile["sha256"] == stage.manifest["profileSha256"], "Action evidence requires the retained NU6.3 lane")
    inputs = [profile, observation["receipt"], _bound(observation, runtime / "inputs/profile.json", "Action profile copy")]
    require(inputs[-1]["sha256"] == profile["sha256"], "Action runtime profile copy differs")
    for name, digest in (("manifest.json", NU63_MANIFEST_SHA256), ("prefix.index.jsonl", NU63_INDEX_SHA256),
                         ("controls.index.jsonl", stage.manifest["controlsSha256"])):
        artifact = _bound(observation, stage.corpus / name, "Action corpus")
        require(artifact["sha256"] == digest, f"Action corpus {name} differs from its original pin")
        inputs.append(artifact)
    for name in ("events.jsonl", "input-files.jsonl", "identities.json", "identities-after.json",
                 *(f"frames/{role}.jsonl" for role in ("primary-lean", "primary-modern-primitives")),
                 *(f"logs/{role}.{side}.raw" for role in ("primary-lean", "primary-modern-primitives")
                   for side in ("stdin", "stdout"))):
        inputs.append(_bound(observation, runtime / name, "Action historical capture"))
    runtime_id = _load(runtime / "identities.json", "Action runtime identities")
    _strict_equal(_load(runtime / "identities-after.json", "Action final runtime identities"), runtime_id,
                  "Action source/profile/executable start/end identity")
    require(runtime_id["profileSha256"] == profile["sha256"] and runtime_id["profileId"] == LANE
            and runtime_id["sourceArchives"]["canopy"]["revision"] == _ZEBRA, "Action runtime source identity differs")

    executables = {}
    command = observation["command"]
    for role, flag in (("worker", "--worker"), ("canopy", "--canopy-adapter")):
        option_at = _one((index for index, value in enumerate(command) if value == flag), f"Action {role} invocation")
        actual = executable(Path(command[option_at + 1]), executable=True)
        require(actual in observation["executables"], f"Action {role} executable was not sealed by the stage")
        _strict_equal({key: actual[key] for key in ("bytes", "sha256")}, runtime_id["binaries"][role],
                      f"Action {role} runtime executable identity")
        inputs.append(actual)
        executables[role] = actual

    root = profile_path.parent.parent
    protocol_lock, protocol_artifact = _protocol_source(root)
    sdk_lock = root / "crates/offline-native/Cargo.lock"
    packages = tomllib.loads(sdk_lock.read_text(encoding="utf-8"))["package"]
    sdk = {}
    for name, version in sdk_versions.items():
        package = _one((package for package in packages if package["name"] == name), f"Action SDK {name}")
        require(package["version"] == version and package["source"] == "registry+https://github.com/rust-lang/crates.io-index"
                and type(package.get("checksum")) is str, f"Action SDK {name} pin differs")
        sdk[name] = {key: package[key] for key in ("version", "checksum")}
    sdk_artifact = identity(sdk_lock)
    inputs.extend((protocol_lock, protocol_artifact, sdk_artifact))
    return inputs, {"profile": profile, "protocol": {"revision": _PROTOCOL, "artifact": protocol_artifact},
                    "zebraRevision": _ZEBRA, "executables": executables, "sdkLock": sdk_artifact, "sdk": sdk,
                    "stageSourceSha256": observation["sourceSha256"], "contractSha256": observation["contractSha256"],
                    "toolchains": observation["toolchains"]}


def _retained_raw(stage: _Stage, entry: Json, label: str, retained: dict[str, Json]) -> tuple[bytes, Json]:
    from mixed_block_context import _raw

    raw = _raw(stage.corpus, entry, label)
    path = (Path("inputs/corpus") / entry["path"]).as_posix()
    copy_id = identity(stage.runtime / path)
    _strict_equal(retained.get(path), {**copy_id, "path": path}, f"{label}.retained-raw-inventory")
    require(copy_id["sha256"] == sha256(raw).hexdigest(), f"{label}: archive has a different raw original")
    return raw, copy_id


def _captures(stage: _Stage, raw_inputs: dict[str, tuple[bytes, Json]]):
    native = SessionCapture.at(stage.runtime, "primary-modern-primitives")
    worker = SessionCapture.at(stage.runtime, "primary-lean")
    hello_req, hello_res, _ = native.exchange(1)
    _strict_equal(records(hello_req), [{"schemaVersion": 2, "command": "hello"}], "Action native hello request")
    hello, = records(hello_res)
    _strict_equal({key: hello.get(key) for key in ("schemaVersion", "outcome", "profileId", "profileSha256", "sourcePin")},
                  {"schemaVersion": 2, "outcome": "ok", "profileId": LANE,
                   "profileSha256": stage.manifest["profileSha256"], "sourcePin": _ZEBRA}, "Action native hello")
    close_req, close_res, _ = native.exchange(len(native.frames) - 1)
    _strict_equal(records(close_req), [{"schemaVersion": 2, "command": "close"}], "Action native close request")
    _strict_equal(records(close_res), [{"schemaVersion": 2, "outcome": "closed"}], "Action native close response")

    target_raw = {raw.hex(): name for name, (raw, _) in raw_inputs.items()}
    target_sha = {sha256(raw).hexdigest(): name for name, (raw, _) in raw_inputs.items()}
    require(len(target_raw) == len(target_sha) == len(raw_inputs), "Action case raw identities alias")

    def index(capture, name_of):
        found = {}
        def select(row):
            return name_of(row) in raw_inputs
        for sequence in capture.select_requests(select):
            payload, _, _ = capture.exchange(sequence)
            name = name_of(records(payload)[0])
            require(name not in found, f"{name}: duplicate selected capture request")
            found[name] = sequence
        require(set(found) == set(raw_inputs), "Action capture omits a required original or negative")
        return found

    projects = index(native, lambda row: target_raw.get(row.get("rawBlock")) if row.get("command") == "project" else None)
    prepares = index(worker, lambda row: target_sha.get(row["block"].get("rawSha256"))
                     if row.get("command") == "prepare" else None)
    return native, worker, projects, prepares


def _check_action_plan(jobs: list[Json], expected: list[BundleExpectation], name: str) -> None:
    require(type(jobs) is list and all(type(job) is dict and type(job.get("kind")) is int for job in jobs),
            f"{name}: prepared job kinds are not exact integers")
    selected = [job for job in jobs if job.get("kind") in (11, 15)]
    require(len(selected) == len(expected), f"{name}: prepared Action job inventory differs")
    for index, (job, bundle) in enumerate(zip(selected, expected, strict=True)):
        _strict_equal({key: job.get(key) for key in bundle.job}, bundle.job, f"{name}.prepared-Action-job[{index}]")


def _route(stage: _Stage, captures, name: str, raw: bytes, expected: list[BundleExpectation], *,
           invalid: tuple[int, str] | None = None) -> Json:
    native, worker, projects, prepares = captures
    project_at, prepare_at = projects[name], prepares[name]
    project = native.exchange(project_at)
    execute = native.exchange(project_at + 2)
    prepare = worker.exchange(prepare_at)
    finalize = worker.exchange(prepare_at + 2)
    _strict_equal(records(project[0]), [{"schemaVersion": 2, "command": "project", "rawBlock": raw.hex()}],
                  f"{name}.native-original-request")
    projection, = records(project[1])
    native_request, = records(execute[0])
    native_response, = records(execute[1])
    lean_request, = records(prepare[0])
    lean_prepared, = records(prepare[1])
    lean_finalize, = records(finalize[0])
    lean_response, = records(finalize[1])
    block = projection["block"]
    receipts = native_response["receipts"]
    for frame, fields in ((projection, {"outcome": "ok"}), (native_request, {"command": "execute"}),
                          (native_response, {"outcome": "ok"}), (lean_request, {"command": "prepare"}),
                          (lean_prepared, {"outcome": "prepared"}), (lean_finalize, {"command": "finalize"})):
        _strict_equal({key: frame.get(key) for key in ("schemaVersion", *fields)}, {"schemaVersion": 2, **fields},
                      f"{name}.protocol")
    job = expected[0].job
    for from_key, to_key in (("hash", "blockHash"), ("parentHash", "parentHash"), ("rawSha256", "rawSha256")):
        _strict_equal(block[from_key], job[to_key], f"{name}.raw-bound-projection.{from_key}")
    _strict_equal(lean_request["block"], block, f"{name}.native-to-Lean-projection")
    _strict_equal(lean_request["receivedAt"], stage.manifest["receivedAt"], f"{name}.original-received-time")
    native_jobs = native_request["jobs"]
    _strict_equal(lean_prepared["jobs"], native_jobs, f"{name}.Lean-to-native-ordered-plan")
    _check_action_plan(native_jobs, expected, name)
    _strict_equal(lean_finalize["receipts"], receipts, f"{name}.native-to-Lean-finalization")
    received_jobs = [receipt["job"] for receipt in receipts]
    _strict_equal(received_jobs, native_jobs if invalid is None else native_jobs[:len(receipts)], f"{name}.receipt-schedule")
    if invalid is not None:
        require(receipts and receipts[-1]["ok"] is False and all(row["ok"] is True for row in receipts[:-1]),
                f"{name}: this was not the first native rejection")
    match_receipts(expected, receipts, invalid_action=invalid)
    return {"projection": block, "receipts": receipts, "verdict": lean_response,
            "frames": {"native": project[2] + execute[2], "lean": prepare[2] + finalize[2]},
            "prepareSequence": prepare_at, "finalizeSequence": prepare_at + 2}


def _expectations(trace: Trace, height: int, profile: bytes, selectors: tuple, name: str
                  ) -> tuple[list[BundleExpectation], list[Json]]:
    block = trace.blocks[height]
    previous = {ordinal: [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}
                          for coin in trace.contexts[height, ordinal]] for ordinal in range(len(block.transactions))}
    require(block.raw is not None, f"{name}: input is not original source bytes")
    expected = read_block(block.raw, profile_bytes=profile, height=height, previous_outputs=previous)
    source = []
    for bundle in expected:
        ordinal, obs = bundle.job["txIndex"], bundle.observation
        tx = block.transactions[ordinal]
        _strict_equal(bundle.source_spans["transaction"], list(tx.interval), f"{name}.original ordered interval")
        _strict_equal(obs["format"], tx.version, f"{name}.original format")
        source.append((ordinal, obs["pool"], obs["format"], obs["revision"], obs["flags"], obs["balance"], len(obs["actions"])))
    require(tuple(source) == selectors, f"{name}: exact original pool/transaction/revision/Action selection differs")
    bundles = [{"job": bundle.job, "transactionId": block.transactions[bundle.job["txIndex"]].txid,
                "coinbase": block.transactions[bundle.job["txIndex"]].coinbase, "sourceSpans": bundle.source_spans,
                "previousOrigins": [coin.record() | {"originTransactionOrdinal": coin.origin[1]}
                                    for coin in trace.contexts[height, bundle.job["txIndex"]]],
                "independentInput": {**bundle.observation, "source": "independent-original-byte-reference"},
                "independentPaddedInstances": bundle.padded_instances}
               for bundle in expected]
    return expected, bundles


def _check_repair_gap(worker: SessionCapture, first: int, stop: int, name: str) -> Json:
    """Only snapshots and unsuccessful candidate attempts can intervene."""
    messages = worker.messages(first, stop)
    responses = {"prepare": ("prepared", "rejected"), "finalize": ("rejected",)}
    counts = {"snapshots": 0, "snapshotPages": 0, "prepares": 0, "finalizes": 0, "rejections": 0}

    def response(*allowed: str) -> str:
        selected = next(messages, None)
        require(selected is not None, f"{name}: truncated intervening worker reply")
        frame, message = selected
        outcome = message.get("outcome")
        require(frame["direction"] == "response" and type(message.get("schemaVersion")) is int
                and message["schemaVersion"] == 2 and outcome in allowed,
                f"{name}: unexpected intervening worker reply at sequence {frame['sequence']}")
        return outcome

    for frame, message in messages:
        command = message.get("command")
        require(frame["direction"] == "request" and type(message.get("schemaVersion")) is int
                and message["schemaVersion"] == 2 and command in ("snapshot", "prepare", "finalize"),
                f"{name}: unexpected intervening worker request at sequence {frame['sequence']}")
        if command == "snapshot":
            response("snapshot_begin")
            counts["snapshots"] += 1
            while response("snapshot_page", "snapshot_end") == "snapshot_page":
                counts["snapshotPages"] += 1
        else:
            counts[command + "s"] += 1
            counts["rejections"] += response(*responses[command]) == "rejected"
    return {"firstSequence": first, "nextPrepareSequence": stop, **counts}


def _inventory(cases: list[Json]) -> None:
    typed = {case["id"]: case["receiptLevel"] for case in cases}
    require(len(typed) == len(cases) and typed == _CASE_LEVELS,
            "Action evidence missing, duplicate, substituted or mislabeled required cases")


def _publish(output: Path, families: dict[str, int], authorities: Json, cases: list[Json],
             inputs: list[Json], control: Json) -> list[Json]:
    # Historical captures and the test source are sealed inputs, not files
    # produced under this gate's output directory. Keep both identities.
    inputs = [*inputs, control["script"]]
    require(all(identity(Path(item["path"])) == item for item in inputs),
            "Action source or historical capture changed during qualification")
    report = output / "orchard-action-evidence.json"
    with report.open("x", encoding="utf-8") as stream:
        json.dump({"families": families, "authorities": {**authorities, "inputs": inputs}, "cases": cases,
                   "referenceScope": "input comparison only, not verifier truth or soundness",
                   "paddedRowsScope": "independent expectations; private SDK arrays were not observed"}, stream)
        stream.write("\n")
    return [control["stdout"], control["stderr"], identity(report)]


def run(stage: _Stage, output: Path, profile_path: Path) -> tuple[dict[str, int], list[dict], list[dict]]:
    """Consume only the already-open fresh historical NU6.3 stage."""
    profile_path = profile_path.resolve(strict=True)
    output.mkdir(parents=True, exist_ok=True)
    inputs, authorities = _sealed(stage, profile_path)
    profile = profile_path.read_bytes()
    consensus = stage.profile["consensus"]
    from mixed_block_context import _raw

    controls = {item.name: stage.controls[item.name] for item in _NEGATIVES}
    retained = {}
    for row in _rows(stage.runtime / "input-files.jsonl"):
        require(row["path"] not in retained, "Action runtime raw inventory contains a duplicate path")
        retained[row["path"]] = row
    entries = {**{name: stage.index[height] for height, name in _ORIGINAL_IDS.items()},
               **{item.identifier: controls[item.name] for item in _NEGATIVES}}
    raw_inputs = {name: _retained_raw(stage, entry, name, retained) for name, entry in entries.items()}
    inputs.extend(artifact for _, artifact in raw_inputs.values())
    captures = _captures(stage, raw_inputs)
    control_states = {f"{name}-{side}" for name in controls for side in ("before", "after")}
    events = tuple((index, row) for index, row in enumerate(_rows(stage.runtime / "events.jsonl"))
                   if row.get("lane") == "primary" and (
                       (row.get("kind") == "block" and row.get("height") in _SOURCES)
                       or (row.get("kind") == "consensus_control" and row.get("control", {}).get("name") in controls)
                       or (row.get("kind") == "complete_state_equal" and row.get("label") in control_states)))
    amounts = {"maturity": consensus["subsidy"]["coinbaseMaturity"], "max_money": consensus["subsidy"]["maxMoney"]}
    originals_by_height = {height: raw_inputs[name][0] for height, name in _ORIGINAL_IDS.items()}
    trace = replay_original((originals_by_height[index] if index in originals_by_height else
                             _raw(stage.corpus, stage.index[index], f"Action UTXO H{index}")
                             for index in range(max(_SOURCES) + 1)),
                            genesis=bytes.fromhex(consensus["genesis"]["rawHex"]), **amounts)
    cases = []
    healthy = {}
    for height, name in _ORIGINAL_IDS.items():
        expected, bundles = _expectations(trace, height, profile, _SOURCES[height], name)
        route = _route(stage, captures, name, raw_inputs[name][0], expected)
        order, event = _one(((index, row) for index, row in events if row["kind"] == "block" and row["height"] == height), name)
        retained_block = stage.transitions[height]
        _strict_equal(route["receipts"], retained_block[3]["receipts"], f"{name}.primary-accepted-receipts")
        _strict_equal(route["verdict"], retained_block[5], f"{name}.primary-accepted-verdict")
        _strict_equal(event["candidate"], {"outcome": "accepted", "response": route["verdict"], "failedNativeKind": None},
                      f"{name}.accepted-event-verdict")
        require(event["canopyFullCommitPresent"] is True and len(event["references"]) == 1,
                f"{name}: missing continuous pinned Zebra reference")
        [zebra] = event["references"]
        entry = entries[name]
        _strict_equal({key: zebra.get(key) for key in ("outcome", "height", "blockHash")},
                      {"outcome": "accepted", "height": height, "blockHash": entry["blockHash"]}, f"{name}.Zebra-acceptance")
        _strict_equal({key: event[key] for key in ("height", "blockHash", "rawSha256", "parentHash")},
                      trace.blocks[height].record(height), f"{name}.event-source")
        ledger = event["acceptedLedgerObservation"]
        _strict_equal(ledger["rawBoundProjection"], route["projection"], f"{name}.accepted-projection")
        _strict_equal(ledger["primitiveReceipts"], route["receipts"], f"{name}.accepted-ledger-receipts")
        require(ledger["nativeSuppliedMonetaryState"] is False, f"{name}: foreign installed monetary state")
        before, after = stage.snapshots[height - 1], stage.snapshots[height]
        for snapshot, tip in ((before, event["parentHash"]), (after, event["blockHash"])):
            _strict_equal(snapshot["identity"]["tip"], tip, f"{name}.parent-or-installed-tip")
        cases.append({"id": name, "receiptLevel": "genuine-native-accepted", "executions": 1,
                      "scope": trace.blocks[height].record(height), "raw": raw_inputs[name][1], "bundles": bundles,
                      "state": {"parent": before, "installed": after}, "frames": route["frames"], "eventOrder": order})
        healthy[height] = expected, route, order

    for item in _NEGATIVES:
        height, name = item.height, item.identifier
        control = controls[item.name]
        require(control["parentHeight"] == height - 1 and control["witnessHeight"] == height
                and control["parentHash"] == stage.index[height - 1]["blockHash"] and control["target"] == item.target
                and control["targetedNativeKind"] == item.kind and control["sourceStage"] == "commit"
                and control["sourceCode"] == "zebra_rejected"
                and control["sourceDetail"] == "Transaction(Halo2VerificationFailed)", f"{name}: negative selector changed")
        raw, retained_raw = raw_inputs[name]
        # Every parent block was read and bound above. Replace only the selected
        # tip, and replay independently so its context is not copied from the healthy receipt.
        alternative = replay_component((*trace.blocks[:height], read_original(raw)), genesis=trace.blocks[0], **amounts)
        expected, bundles = _expectations(alternative, height, profile, item.selectors, name)
        route = _route(stage, captures, name, raw, expected, invalid=(1, item.pool))
        rejected = {"schemaVersion": 2, "outcome": "rejected", "stage": "finalize", "reasonCode": "native_invalid"}
        _strict_equal(route["verdict"], rejected, f"{name}.primary-finalizer-rejection")
        order, event = _one(((index, row) for index, row in events if row["kind"] == "consensus_control"
                             and row["control"]["name"] == item.name), name)
        _strict_equal(event["control"], control, f"{name}.indexed-control-event")
        _strict_equal(event["height"], height, f"{name}.rejection-height")
        _strict_equal(event["candidate"], {"outcome": "rejected", "response": rejected, "failedNativeKind": item.kind},
                      f"{name}.rejected-event-verdict")
        _strict_equal(event["references"], [{"schemaVersion": 2, "outcome": "rejected", "stage": "commit",
                      "reasonCode": control["sourceCode"], "reason": control["sourceDetail"]}], f"{name}.Zebra-rejection")
        require(event["expectedConsensusNegative"] is True and event["observedConsensusNegative"] is True,
                f"{name}: rejected event was not the required genuine negative")
        good_expected, good_route, good_order = healthy[height]
        if item.pool == "ironwood":
            _strict_equal(event["primitiveBoundary"], {"blockHash": alternative.blocks[height].block_hash,
                                                       "receipts": route["receipts"]}, f"{name}.native-first-failure")
            previous, altered = good_expected[1].observation, expected[1].observation
            require(previous["proof"] != altered["proof"], f"{name}: Ironwood proof did not change")
            _strict_equal(altered, {**previous, "proof": altered["proof"]}, f"{name}.Ironwood-proof-only")
            _strict_equal(expected[0].observation, good_expected[0].observation, f"{name}.unmodified-Orchard")
            baseline_raw = originals_by_height[height]
            head = trace.blocks[height].header_stop
            start, stop = expected[1].source_spans["proof"]
            require(head is not None and head == alternative.blocks[height].header_stop
                    and [start, stop] == good_expected[1].source_spans["proof"]
                    and baseline_raw[head:start] == raw[head:start] and baseline_raw[stop:] == raw[stop:],
                    f"{name}: control changed non-proof transaction bytes")

        snapshot_orders = []
        for side in ("before", "after"):
            at, snapshot = _one(((index, row) for index, row in events if row["kind"] == "complete_state_equal"
                                 and row["height"] == height - 1 and row["label"] == f"{item.name}-{side}"), f"{name}.{side}")
            _strict_equal(snapshot["state"], stage.states[height - 1], f"{name}.{side}-parent-state")
            _strict_equal(_one((row["snapshot"] for row in snapshot["snapshots"] if row["source"] == "candidate"), name),
                          stage.snapshots[height - 1], f"{name}.{side}-complete-parent-snapshot")
            snapshot_orders.append(at)
        require(snapshot_orders[0] < order < snapshot_orders[1] < good_order
                and route["finalizeSequence"] < good_route["prepareSequence"], f"{name}: healthy repair is not after rejection")
        gap = _check_repair_gap(captures[1], route["finalizeSequence"] + 2, good_route["prepareSequence"], name)
        cases.append({"id": name, "receiptLevel": "genuine-native-rejected", "executions": 1,
                      "scope": alternative.blocks[height].record(height), "raw": retained_raw, "bundles": bundles,
                      "targetNativeKind": item.kind, "control": item.name, "frames": route["frames"], "eventOrder": order,
                      "unchangedParent": stage.snapshots[height - 1], "comparisonEventOrders": snapshot_orders,
                      "sameWorkerGap": gap,
                      "healthySameParent": _ORIGINAL_IDS[height]})

    test_counts, tests, _ = run_unittest_controls(profile_path.parent.parent, output, gate="orchard-action-reference",
                                                  tests=("orchard_action_reference.py",), family=_CONTROLS)
    [test] = tests
    require(_CONTROL_TESTS <= set(test["passedCases"]), "Action evidence is missing a required independent control")
    cases.append({**test, "id": _CONTROL_ID, "receiptLevel": "standalone-reference"})
    _inventory(cases)
    families = {_SOURCE_INVENTORY: len(_SOURCES), _REVISIONS: len({_PRE, _FIXED, _POST}),
                _AUTHORIZATION: sum(len(case["bundles"]) for case in cases if case["receiptLevel"] == "genuine-native-accepted"),
                _REJECTIONS: len(_NEGATIVES), **test_counts}
    require(set(families) == FAMILIES and all(value > 0 for value in families.values()), "Action evidence family omitted")
    return families, cases, _publish(output, families, authorities, cases, inputs, test)
