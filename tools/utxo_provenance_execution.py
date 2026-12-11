"""Qualify the landed mixed executor on fixed original histories, not DTO replay."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import json
import os
import runpy
import sys

from historical_capture import SessionCapture, records, require
from historical_mixed_block_commitments import check_note_trace, note_tree_args
from historical_note_tree_reference import decode_frontier
from mixed_block_context import _assert_note_installation
from mixed_block_reference import evaluate
from observations import fresh_pass, identity, source_closure
from utxo_provenance_evidence import (CASE_FIELDS, EXEC_SCOPE, GENUINE_CASES, KEYED_SCOPE, REJECTIONS, Corpus,
    _check_projection, check_current_projection, check_snapshot, expected_epoch, reconcile_genuine_prefix,
    require_exact, require_rejection_receipts, validate_report)
from utxo_provenance_reference import Block, NULL, Trace, read_original, signing
from utxo_provenance_requirements import SCENARIO, inventory, signing_selector
import zip229_reference as v6
import zip244_reference as v5

GATE = "history-utxo-provenance"
TARGET = "historical_utxo_mixed_probe"
PROFILES = tuple(sorted({case.profile_id for case in GENUINE_CASES.values()}))
PROVIDER = "tools/utxo_provenance_primitives.py"
KEYED_FAMILY = "utxo-keyed-snapshot-controls"
RESET_FAMILY = "utxo-active-reset-behavioral-kill"
FAMILIES = {"utxo-computed-byte-producer", "utxo-checked-history", "utxo-computed-signing", KEYED_FAMILY,
            RESET_FAMILY, "utxo-provenance-structural-signing", "utxo-provenance-structural-wrong-index"}


def _wire(value: object) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def capture_inputs(runtime: Path, profile_id: str) -> list[dict]:
    files = {runtime / item for item in ("inputs/profile.json", "inputs/corpus/manifest.json",
             "inputs/corpus/prefix.index.jsonl", "inputs/corpus/controls.index.jsonl")}
    labels = {"primary-lean"} | {case.native_label for case in GENUINE_CASES.values() if case.profile_id == profile_id}
    for label in labels:
        files.update((runtime / f"frames/{label}.jsonl", runtime / f"logs/{label}.stdin.raw",
                      runtime / f"logs/{label}.stdout.raw"))
    return [identity(path) for path in sorted(files)]


def _current_authority(paths: list[Path], *, source: str, contract: str, toolchains: dict) -> tuple[dict, list[dict]]:
    runtimes, observations = {}, []
    for path in paths:
        row = json.loads(path.read_bytes())
        name = row["scenario"]
        require(name in PROFILES and name not in runtimes, f"unexpected or duplicate native observation {name}")
        require(row.get("workload") == "bounded-verification"
                and fresh_pass(row, contract=contract, source=source, toolchains=toolchains),
                f"{name}: native observation is missing, stale or not a current bounded run")
        runtime = Path(row["receipt"]["path"]).parent
        identities = capture_inputs(runtime, name)
        require(all(item in row["evidence"] for item in identities), f"{name}: native capture streams are not sealed")
        runtimes[name] = runtime
        observations.append(identity(path))
    require(set(runtimes) == set(PROFILES), "incomplete current native observation inventory")
    return runtimes, observations

def _archive_request(capture: SessionCapture, sequence: int) -> dict:
    request, _, _ = capture.exchange(sequence)
    value, = records(request)
    return value


def _native_rejection(path: Path, corpus: Corpus, name: str) -> dict:
    control, block = corpus.controls[name]
    capture = SessionCapture.at(path, "primary-canopy")
    numbers = capture.select_requests(lambda row: row.get("command") == "validate"
        and row.get("commit") is False and row.get("rawBlock") == block.raw.hex())
    require(len(numbers) == 1, f"{name}: expected one actual pinned native proposal")
    request, response, frame_ids = capture.exchange(numbers[0])
    actual, = records(response)
    require_exact([actual.get("outcome"), actual.get("stage"), actual.get("reasonCode"), actual.get("reason")],
                  ["rejected", control["sourceStage"], control["sourceCode"], control["sourceDetail"]], name + "/native")
    return {"request": records(request)[0], "response": actual, "frames": frame_ids}


def _vector(coins) -> list[dict]:
    return [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()} for coin in coins]


def _digest_nodes(node: dict, table: dict) -> None:
    key = node["personalization"], node["input"]
    require(table.setdefault(key, node["digest"]) == node["digest"], "inconsistent independent BLAKE transcript")
    for child in node["children"]:
        _digest_nodes(child, table)


def signing_fixture(trace: Trace, height: int, ordinal: int, target: str, *, input_index: int | None,
                    hash_type: int | None) -> tuple[dict, dict]:
    block = trace.blocks[height]
    selected = block.transactions[ordinal]
    legacy, modern = {}, {}
    for tx in block.transactions[:ordinal + 1]:
        if tx.format in ("v5", "v6"):
            reader = v5 if tx.format == "v5" else v6
            original = reader.parse(block.raw, *tx.interval)
            _digest_nodes(reader.txid_tree(original), modern)
            _digest_nodes(reader.authorization_tree(original), modern)
        else:
            original = block.raw[slice(*tx.interval)]
            first = sha256(original).digest()
            legacy[original.hex()] = first.hex()
            legacy[first.hex()] = sha256(first).hexdigest()
    transparent = target == "transparent"
    expected = signing(trace, height, ordinal, target="transparent" if transparent else "shielded",
                       input_index=input_index, hash_type=hash_type)
    reader = v5 if selected.format == "v5" else v6
    original = reader.parse(block.raw, *selected.interval)
    _digest_nodes(reader.signature_tree(original, expected["request"]), modern)
    span = None
    if not transparent:
        signature = original.sapling_binding_sig
        require(signature is not None and len(signature) == 64 and block.raw.count(signature) == 1,
                "expected one identifiable original Sapling binding span")
        start = block.raw.index(signature)
        require(selected.interval[0] <= start and start + 64 <= selected.interval[1], "foreign Sapling binding span")
        span = [start, start + 64]
    coords = {"ordinal": ordinal, "target": target, "inputIndex": input_index, "hashType": hash_type}
    fixture = coords | {"sha": sorted(legacy.items()), "blake": [(p, b, d) for (p, b), d in sorted(modern.items())]}
    result = coords | {"previousOutputs": expected["request"]["previousOutputs"], "digest": expected["digest"],
                       "authorizationSpan": span}
    return fixture, result


def _freeze_signing(corpus: Corpus, uses: list[dict]) -> tuple[dict, dict]:
    requests, digests = {}, {}
    trace = corpus.trace
    for spec in uses:
        height, ordinal = spec["height"], spec["ordinal"]
        block = trace.blocks[height]
        tx = block.transactions[ordinal]
        label = spec["id"]
        require_exact([block.raw_sha256, tx.txid, tx.format],
                      [spec["rawSha256"], spec["transactionId"], spec["format"]], label + "/original occurrence")
        require_exact([[*coin.origin[:2], coin.origin[3], coin.origin_version]
                       for coin in trace.contexts[height, ordinal]], spec["origins"], label + "/ordered creators")
        fixture, digest = signing_fixture(trace, height, ordinal, spec["target"],
                                          input_index=spec["inputIndex"], hash_type=spec["hashType"])
        require_exact(digest["authorizationSpan"], spec["authorizationSpan"], label + "/authorization span")
        requests.setdefault(height, []).append(fixture)
        digests.setdefault(height, []).append(digest)
    return requests, digests


def _consumer_ids(actual: list[dict], required: list[dict], label: str) -> list[str]:
    require_exact([signing_selector(row) for row in actual], [signing_selector(row) for row in required],
                  label + "/required consumer identities")
    return [row["id"] for row in required]


def _observe_consumers(actual: list[dict], required: list[dict], expected: list[dict], label: str) -> list[str]:
    ids = _consumer_ids(actual, required, label)
    require_exact(actual, expected, label + "/actual prepared digest and vector")
    return ids


def _block_observation(original: Block, height: int, projection: dict, label: str) -> dict:
    require(set(projection) == {"block", "occurrences"}, label + ": missing projection fields")
    dto = projection["block"]
    _check_projection(original, dto, label)
    expected = [{"ordinal": ordinal, "span": list(tx.interval), "format": tx.format, "txid": tx.txid}
                for ordinal, tx in enumerate(original.transactions)]
    require_exact(projection["occurrences"], expected, label + "/exact byte intervals")
    txs = []
    for loc, tx in zip(projection["occurrences"], dto["transactions"], strict=True):
        inputs = [{k: row[k] for k in ("prevHash", "index")} for row in tx["inputs"]]
        txs.append({"transactionOrdinal": loc["ordinal"], "transactionId": tx["hash"], "interval": loc["span"],
                    "format": loc["format"], "versionWord": tx["version"] + (0x80000000 if tx["overwintered"] else 0),
                    "originVersion": tx["version"], "coinbase": [(r["prevHash"], r["index"]) for r in inputs] == [NULL],
                    "inputs": inputs, "outputs": [row | {"outputOrdinal": i} for i, row in enumerate(tx["outputs"])]})
    return {"block": {"height": height, "blockHash": dto["hash"], "parentHash": dto["parentHash"],
                      "rawSha256": dto["rawSha256"]}, "transactions": txs}


def _normalized_rounds(rounds: list[dict], label: str) -> tuple[int | None, list[dict]]:
    """The job namespace may differ; every other field must be the same checked call."""
    normalized = []
    job = None
    phase = 0
    for row in rounds:
        require(set(row) == {"format", "branchId", "request", "replies"}, label + ": malformed history round")
        request = row["request"]
        role = request["occurrence"]
        require(type(role) is int and phase <= role <= 1, label + ": reversed MMR phase")
        phase = role
        candidate = request["job"]
        require(type(candidate) is int and (job is None or job == candidate), label + ": mixed history job")
        job = candidate
        require(len(row["replies"]) == 1, label + ": no exact checked reply")
        reply, = row["replies"]
        require_exact({k: v for k, v in reply.items() if k != "digest"}, request, label + "/MMR reply echo")
        normalized.append(row | {"request": request | {"job": 0}, "replies": [reply | {"job": 0}]})
    return job, normalized


@dataclass(frozen=True)
class _Step:
    label: str
    request: dict
    block: Block
    height: int
    rounds: list[dict]
    rejection: dict | None = None


def _plan(corpus: Corpus, frozen: dict, path: Path, case_id: str, signing_requests: dict) -> list[_Step]:
    capture = SessionCapture.at(path, "primary-lean")
    case = GENUINE_CASES[case_id]
    candidate = frozen["candidate"]
    plan = []
    for height, block in enumerate(corpus.trace.blocks):
        accepted = candidate["accepted"][height]
        if case.control and corpus.controls[case.control][0]["parentHeight"] + 1 == height:
            name = case.control
            _, raw = corpus.controls[name]
            prior = candidate["rejected"][name]
            stage, code = REJECTIONS[name]
            request = {"kind": "block", "raw": raw.raw.hex(), "receivedAt": prior["request"]["receivedAt"],
                       "finalize": prior.get("finalize"), "snapshot": True, "signing": []}
            plan.append(_Step(name, request, raw, height, [], {"stage": stage, "code": code}))
        command = _archive_request(capture, accepted["requestSequence"])
        selected = height in case.snapshots
        if height == 0:
            frame = {"kind": "genesis", "raw": block.raw.hex(), "initialize": command, "snapshot": selected}
            plan.append(_Step("H0", frame, block, height, []))
            continue
        prepare = _archive_request(capture, accepted["prepareSequence"])
        frame = {"kind": "block", "raw": block.raw.hex(), "receivedAt": prepare["receivedAt"],
                 "finalize": command, "snapshot": selected, "signing": signing_requests.get(height, [])}
        plan.append(_Step(f"H{height}", frame, block, height, accepted["response"]["historyStage"]["rounds"]))
    return plan


def _validate_plan(history: dict, plan: list[_Step], uses: list[dict]) -> list[str]:
    """Freeze topology and exact selectors before submitting any request for this case."""
    required = []
    rejection = history["rejection"]
    for height in range(history["through"] + 1):
        if rejection is not None and height == rejection["height"]:
            required.append([rejection["id"], height, "block", True, {key: rejection[key] for key in ("stage", "code")}])
        required.append([f"H{height}", height, "block" if height else "genesis", height in history["snapshots"], None])
    require_exact([[step.label, step.height, step.request["kind"], step.request["snapshot"], step.rejection] for step in plan],
                  required, history["profile"] + "/required history steps")
    observed = []
    for step in plan:
        label = f"{history['profile']}/{step.label}"
        required_here = [row for row in uses if row["height"] == step.height] if step.rejection is None else []
        observed.extend(_consumer_ids(step.request.get("signing", []), required_here, label))
        if required_here:
            raw = sha256(bytes.fromhex(step.request["raw"])).hexdigest()
            require(all(row["rawSha256"] == raw for row in required_here), label + "/planned original occurrence")
    return observed


def _state(state: dict, corpus: Corpus, height: int, label: str) -> None:
    require_exact({key: state.get(key) for key in ("height", "tip", "profileSha256")},
                  {"height": height, "tip": corpus.trace.blocks[height].block_hash,
                   "profileSha256": corpus.profile_sha256}, label)


def _observe(corpus: Corpus, plan: list[_Step], observations: list[dict], *, uses: list[dict] = (),
             digests: dict | None = None) -> dict:
    require(len(observations) == len(plan), "computed route omitted or duplicated a planned occurrence")
    before, jobs, last_note_job = None, set(), 0
    note_parent = {}
    accepted, snapshots, snapshot_frames, refusals, consumers = [], {}, {}, {}, {}
    consumer_ids = []
    for step, response in zip(plan, observations, strict=True):
        label = f"{corpus.profile_id}/{step.label}"
        require_exact(response["before"], before, label + "/actual retained parent")
        require_exact(response["reason"], step.rejection, label + "/checked result reason")
        job, current = _normalized_rounds(response["historyTrace"], label)
        _, expected = _normalized_rounds(step.rounds, label + "/native tape")
        require_exact(current, expected, label + "/computed checked MMR")
        require(job is None or job not in jobs, label + ": repeated history job")
        if job is not None:
            jobs.add(job)
        if step.height and (step.rejection is None or step.rejection["stage"] == "finalize"):
            block_identity = {"hash": step.block.block_hash, "parentHash": step.block.parent_hash,
                              "rawSha256": step.block.raw_sha256}
            note_job = check_note_trace(response.get("noteTreeTrace"), block_identity, label,
                active=step.rejection is None and step.height >= corpus.activations["nu5"])
            require_exact(response["noteTreesBefore"], note_parent, label + "/retained note trees")
            if step.rejection is None and note_job is not None:
                receipts = step.request["finalize"]["receipts"]
                note_after = response["noteTreesAfter"]
                expected = {}
                for pool, kind, era in (("orchard", 12, "nu5"), ("ironwood", 16, "nu6_3")):
                    activation = corpus.activations.get(era)
                    if activation is None or step.height < activation:
                        continue
                    matches = [row for row in receipts if row["job"]["kind"] == kind]
                    require(len(matches) == 1, label + f": missing {pool} append receipt")
                    receipt = matches[0]
                    frontier = receipt[pool + "Frontier"]
                    count, _ = decode_frontier(bytes.fromhex(frontier))
                    expected.update({pool + "Root": receipt[pool + "Root"],
                                     pool + "Frontier": frontier, pool + "LeafCount": count})
                require_exact(note_after, expected, label + "/installed note trees versus redundant receipts")
                raw = step.block.raw
                original = evaluate({"id": label, "job": 1, "sourceHex": raw.hex(), "start": 0,
                                     "limit": len(raw), "parentHistoryRoot": None})["block"]
                require_exact({key: original[key] for key in block_identity}, block_identity,
                              label + "/original note candidate")
                _assert_note_installation(original, receipts, note_parent, note_after,
                                          response["noteTreeTrace"], label)
                note_parent = note_after
            else:
                require_exact(response["noteTreesAfter"], note_parent, label + "/unchanged note trees")
            if note_job is not None:
                require(note_job > last_note_job, label + ": reused or misordered note-tree job")
                last_note_job = note_job
        else:
            require(not {"noteTreeTrace", "noteTreesBefore", "noteTreesAfter"}.intersection(response),
                    label + ": structural response claimed note-tree finalization")
        if step.rejection is not None:
            require_exact(response["outcome"], "rejected", label)
            require_exact(response["after"], before, label + "/noninstallation")
            require_exact(response["signing"], [], label + "/no consumer on rejection")
            require(step.height - 1 in snapshot_frames, label + ": no complete original parent snapshot")
            require_exact(response["snapshot"], snapshot_frames[step.height - 1], label + "/unchanged full state")
            if step.rejection["stage"] == "finalize":
                require_rejection_receipts(step.label, step.request["finalize"]["receipts"], response["jobs"],
                                           corpus.controls[step.label][0]["targetedNativeKind"])
            else:
                require_exact(response["jobs"], None, label + "/no jobs after failed preparation")
            if response["projection"] is not None:
                _block_observation(step.block, step.height, response["projection"], label)
            refusals[step.label] = {"case": step.label, **response["reason"], "block": step.block.record(step.height)}
            continue
        require_exact(response["outcome"], "accepted" if step.height else "initialized", label)
        before = response["after"]
        _state(before, corpus, step.height, label + "/installed identity")
        projected = _block_observation(step.block, step.height, response["projection"], label)
        accepted.append(projected)
        if step.request["snapshot"]:
            snapshot_frames[step.height] = response["snapshot"]
            snapshots[step.height] = check_snapshot(response["snapshot"], corpus, step.height, keyed=True)
        else:
            require_exact(response["snapshot"], None, label + "/snapshot scope")
        contexts = [_vector(corpus.trace.contexts[step.height, ordinal])
                    for ordinal in range(len(step.block.transactions))] if step.height else None
        require_exact(response["contexts"], contexts, label + "/actual ordered preparation vectors")
        receipts = step.request["finalize"]["receipts"] if step.height else None
        require_exact(response["jobs"], [row["job"] for row in receipts] if receipts is not None else None,
                      label + "/actual native job association")
        required_here = [row for row in uses if row["height"] == step.height]
        consumer_ids.extend(_observe_consumers(response["signing"], required_here, (digests or {}).get(step.height, []), label))
        for use, digest in zip(required_here, response["signing"], strict=True):
            transaction = projected["transactions"][digest["ordinal"]]
            require_exact([projected["block"]["rawSha256"], transaction["transactionId"], transaction["format"]],
                          [use["rawSha256"], use["transactionId"], use["format"]], use["id"] + "/computed occurrence")
            require_exact(digest["previousOutputs"], contexts[digest["ordinal"]], label + "/one digest context")
        if required_here:
            consumers[step.height] = response["signing"]
    projection = {"stage": "computed-original-byte-projection", "profile": corpus.profile, "occurrences": accepted}
    check_current_projection(corpus, projection)
    return {"projection": projection, "snapshots": snapshots, "refusals": refusals, "consumers": consumers,
            "consumerIds": consumer_ids}


def _representation_cases(root: Path) -> list[tuple[str, Block]]:
    fixtures = runpy.run_path(str(root / "tests/utxo_provenance_controls.py"))
    raws = {}
    for label in fixtures["FORMATS"]:
        tx = fixtures["wire"](label, (NULL,), ((90, b"\x51"), (90, b"\x51")), 1)
        raws[label] = fixtures["source_block"](fixtures["GENESIS_HASH"], 1, tx)
        if label == "effective-v2":
            literal = (2).to_bytes(4, "little") + tx[4:]
            raws["literal-v2"] = fixtures["source_block"](fixtures["GENESIS_HASH"], 1, literal)
    repeated, = [case["request"] for case in fixtures["mixed_block_cases"].cases() if case["id"] == "mixed-count-8-repeated-v5"]
    raws["mixed-repeated-ordinals"] = bytes.fromhex(repeated["sourceHex"])[repeated["start"]:repeated["limit"]]
    return [(label, read_original(raw)) for label, raw in raws.items()]


def _validate_representations(cases: list[tuple[str, Block]], required: dict) -> None:
    require(len(cases) == len(required), "required representation identities")
    require_exact({label: block.raw_sha256 for label, block in cases}, required, "required representation identities")


def _case_evidence(case_id: str, prior: dict, projection: dict, snapshots: dict, consumers: dict, refusals: dict,
                   native_control: dict | None) -> dict:
    case = GENUINE_CASES[case_id]
    corpus = prior["corpus"]
    trace = corpus.trace
    result = {"profile": corpus.profile, "history": [entry["block"] for entry in projection["occurrences"]],
              "candidateSnapshot": snapshots[case.through], "nativeSnapshot": prior["native"]}
    if case_id == "genesis-positive":
        return result
    if case_id == "same-block-and-repair":
        parent = case.through - 1
        return result | {"before": snapshots[parent], "rejection": refusals[case.control] | {"native": native_control},
                         "afterRejection": snapshots[parent], "context": trace.context(*case.context),
                         "epochContinuity": [snapshots[31], snapshots[32]]}
    if case_id == "epoch-retention-and-spend":
        return result | {"epoch": expected_epoch(corpus, 8), "beforeReset": snapshots[7], "afterReset": snapshots[8],
                         "beforeSpend": snapshots[100], "context": trace.context(*case.context)}
    resolved = prior["candidate"]["contexts"]
    modern = {"projection": projection, "context": [row["context"] for row in resolved.values()],
              "consumer": consumers, "authorization": [row["authorization"] for row in resolved.values()]}
    if case.control:
        modern["rejection"] = refusals[case.control] | {"native": native_control, "unchanged": snapshots[case.through - 1]}
    else:
        modern["creatorSnapshot"] = snapshots[425]
    return result | modern


def collect(root: Path, output: Path, probe: Path, runtimes: dict, obligations: dict, *, source: str, contract: str,
            note_tree_backend: Path, observations: list[dict] | None = None) -> tuple[dict, list, list]:
    from qualification import run_process
    import utxo_provenance_keyed_controls as keyed
    import utxo_provenance_reset as reset
    import utxo_provenance_structural as structural

    required_histories = obligations["histories"]
    require_exact(sorted(GENUINE_CASES), sorted(required_histories), "required configured history identities")
    require_exact(sorted(CASE_FIELDS["execution"]), sorted(required_histories), "required history report identities")
    for case_id, case in GENUINE_CASES.items():
        require_exact(case.profile_id, required_histories[case_id]["profile"], case_id + "/required profile")

    def captured() -> list[dict]:
        return [item for name in PROFILES for item in capture_inputs(runtimes[name], name)]

    inputs = captured()
    command = [str(probe.resolve(strict=True)), sys.executable, str(root / PROVIDER)]
    binary = identity(Path(command[0]), executable=True)
    provider = identity(root / PROVIDER)
    note_args = note_tree_args(note_tree_backend)
    note_backend = identity(Path(note_args[-1]), executable=True)
    env = {**os.environ, "LEAN_ABORT_ON_PANIC": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    cases, artifacts = [], []

    def launch(label: str, requests: list[dict], *, counted: bool = True) -> list[dict]:
        wire = output / f"{label}.requests.jsonl"
        with wire.open("xb") as stream:
            for row in requests:
                stream.write(_wire(row))
        process = []
        finalizing = any(row["kind"] == "block" for row in requests)
        argv = command + note_args if finalizing else command
        _, stdout, _ = run_process(root, output, label, argv, process, stdin=wire, timeout=60, env=env)
        if finalizing:
            process[0]["noteTreeBackend"] = note_backend
        if counted:
            cases.extend(process)
        else:
            invocation = output / f"{label}.invocation.json"
            invocation.write_bytes(_wire(process[0]))
            artifacts.append(identity(invocation))
        require(not (output / f"{label}.stderr.log").read_bytes(), label + ": unexpected probe diagnostics")
        artifacts.append(identity(wire))
        return records(Path(stdout).read_bytes())

    representations = _representation_cases(root)
    required_producers = obligations["representations"]
    _validate_representations(representations, required_producers)
    produced = launch("representations", [{"kind": "projection", "raw": block.raw.hex()} for _, block in representations])
    require(len(produced) == len(representations), "required representation producer omitted")
    for frame, (label, original) in zip(produced, representations, strict=True):
        require_exact(frame["outcome"], "projected", label + "/representation only")
        seen = _block_observation(original, 1, frame["projection"], label)
        require_exact(seen["transactions"], [tx.record(i) for i, tx in enumerate(original.transactions)], label)
        require_exact([frame[field] for field in ("before", "after", "snapshot")], [None, None, None], label)
    require_exact({label: frame["projection"]["block"]["rawSha256"]
                   for (label, _), frame in zip(representations, produced, strict=True)},
                  required_producers, "observed representation identities")
    cases[-1].update(executions=len(representations), scope="computed V1–V6 representation only",
                     passedCases=[label for label, _ in representations])

    profiles, committed, frozen_cases, case_data, signing_ledger = {}, [], {}, {}, {}
    for case_id, case in GENUINE_CASES.items():
        path = runtimes[case.profile_id]
        prior = reconcile_genuine_prefix(path, root / "profiles" / f"{case.profile_id}.json", case_id)
        corpus = prior["corpus"]
        profiles[case.profile_id] = corpus.profile_sha256
        uses = obligations["consumers"].get(case_id, [])
        signing_requests, digests = _freeze_signing(corpus, uses)
        plan = _plan(corpus, prior, path, case_id, signing_requests)
        planned_ids = _validate_plan(required_histories[case_id], plan, uses)
        if case_id in ("same-block-and-repair", "v5-history-consumer", "v6-history-consumer"):
            case_data[case_id] = (corpus, plan)
        native_control = _native_rejection(path, corpus, case.control) if case.control else None
        frozen_projection = {"stage": "computed-original-byte-projection", "profile": corpus.profile,
            "occurrences": [{"block": block.record(h), "transactions": [tx.record(i) for i, tx in enumerate(block.transactions)]}
                            for h, block in enumerate(corpus.trace.blocks)]}
        expected = _case_evidence(case_id, prior, frozen_projection,
            # Archive observations provide page boundaries and independently
            # checked source fields, not evidence about the current map keys.
            {height: entry["observation"] | {"scope": KEYED_SCOPE}
             for height, entry in prior["candidate"]["snapshots"].items()}, digests,
            {step.label: {"case": step.label, **step.rejection, "block": step.block.record(step.height)}
             for step in plan if step.rejection is not None}, native_control)
        frozen_cases[case_id] = expected
        expected_path = output / f"{case_id}.source-expectation.json"
        expected_path.write_bytes(_wire(expected))
        artifacts.append(identity(expected_path))
        observed = _observe(corpus, plan, launch(case_id, [step.request for step in plan]), uses=uses, digests=digests)
        observed_ids = observed["consumerIds"]
        require_exact(observed_ids, planned_ids, case_id + "/planned and observed consumer identities")
        signing_ledger[case_id] = {"profile": corpus.profile, "required": uses, "planned": planned_ids, "observed": observed_ids}
        evidence = _case_evidence(case_id, prior, observed["projection"], observed["snapshots"],
                                  observed["consumers"], observed["refusals"], native_control)
        sigs = len(observed_ids)
        cases[-1].update(executions=1 + sigs, id=case_id, checkedOccurrences=len(observed["projection"]["occurrences"]),
                         preparedConsumers=sigs, plannedConsumerIds=planned_ids, observedConsumerIds=observed_ids,
                         nativeScope=prior["native"]["scope"], scope=EXEC_SCOPE)
        committed.append({"id": case_id, "scope": CASE_FIELDS["execution"][case_id][0], "evidence": evidence})

    corpus, plan = case_data["same-block-and-repair"]
    keyed_result = keyed.run_controls(corpus, plan, launch)
    require_exact(tuple(row["id"] for row in keyed_result["cases"]), keyed.CASE_IDS, "keyed snapshot control identities")
    cases[-1].update(executions=len(keyed_result["cases"]), **keyed_result)
    mutation, mutation_artifacts = reset.run_reset(root, output, probe, root / PROVIDER, corpus, plan,
                                                  note_tree_backend=note_tree_backend)
    cases.append(mutation)
    artifacts.extend(mutation_artifacts)
    prepared_families, prepared_cases, prepared_artifacts = structural.run(root, output, probe, case_data,
        lambda label, requests: launch(label, requests, counted=False), signing_fixture,
        finalizing_args=command[1:] + note_args)
    cases.extend(prepared_cases)
    artifacts.extend(prepared_artifacts)

    ledger_path = output / "required-consumers.json"
    ledger_path.write_bytes(_wire(signing_ledger))
    artifacts.append(identity(ledger_path))
    report = {"schemaVersion": 1, "family": "history-utxo-provenance", "lane": "execution", "sourceSha256": source,
              "contractSha256": contract, "profiles": profiles, "cases": committed}
    validate_report(report, lane="execution", source=source, contract=contract, profiles=profiles, expected_cases=frozen_cases)
    report_path = output / "provenance-execution.json"
    report_path.write_bytes(_wire(report))
    freeze = output / "pinned-native-inputs.json"
    freeze.write_bytes(_wire({"source": source, "contract": contract, "probe": binary, "provider": provider,
                              "noteTreeBackend": note_backend,
                              "nativeCaptures": inputs, "nativeObservations": observations,
                              "nativeScope": "current production tracked-key lookups" if observations is not None
                                             else "retained production tracked-key lookups (not a current native gate)"}))
    require(source_closure(root) == source and identity(Path(command[0]), executable=True) == binary
            and identity(root / PROVIDER) == provider and captured() == inputs
            and identity(Path(note_args[-1]), executable=True) == note_backend
            and all(identity(Path(item["path"])) == item for item in observations or []),
            "source, probe or native capture changed during qualification")
    artifacts.extend((identity(report_path), identity(freeze)))
    return {"utxo-computed-byte-producer": len(representations), "utxo-checked-history": len(committed),
            "utxo-computed-signing": sum(len(row["observed"]) for row in signing_ledger.values()),
            KEYED_FAMILY: len(keyed_result["cases"]), RESET_FAMILY: mutation["executions"], **prepared_families}, cases, artifacts


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    from integrity import read_contract

    source = source_closure(root)
    selected = read_contract(root / "requirements/current-contract.json")
    contract = selected["digest"]
    required, = [row for row in selected["requirements"]["scenarios"] if row["id"] == SCENARIO]
    runtimes, observations = _current_authority(arguments.native_observation, source=source, contract=contract,
                                                 toolchains=json.loads(arguments.toolchains))
    return collect(root, output, arguments.utxo_mixed_probe, runtimes, inventory(required), source=source,
                   contract=contract, note_tree_backend=arguments.note_tree_backend, observations=observations)
