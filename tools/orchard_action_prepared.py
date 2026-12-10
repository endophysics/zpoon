"""Exercise the unmodified Action adapter, not block admission or a faulted verifier."""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from typing import TYPE_CHECKING

from historical_capture import SessionCapture, records
from historical_v5_bytes import _dump, _strict_equal, _strict_load
from observations import canonical_hash, identity
from orchard_action_context import _encoded, _execute, _session
from orchard_action_evidence import LANE, _sealed
from orchard_action_reference import BundleExpectation, read_block
from orchard_action_witness import REQUIRED_CASES, REQUIRED_RETAINED_CASES, _SPEND_CASES
from qualification import QualificationError, require
from v6_reference import _block

if TYPE_CHECKING:
    from mixed_block_context import _Stage

FAMILY = "orchard-action-prepared-per-slot"
CONTROLS = "orchard-action-prepared-evidence-controls"
STREAM_CONTROLS = "orchard-action-prepared-stream-controls"
FAMILIES = frozenset({FAMILY, CONTROLS})
DIRECT_IDS = (*[name for name in REQUIRED_CASES if name.rsplit("/", 1)[1] in _SPEND_CASES],
              *REQUIRED_RETAINED_CASES)
CASE_IDS = tuple(f"prepared/{name}" for name in DIRECT_IDS)
_TIER = "prepared-native-action-authorization"
_SCHEMA = {"schemaVersion": 2}
_ENVELOPE_HEIGHT = 422
_NO_TREE_CONTEXT = {"history": None, "saplingFrontier": "", "sproutAnchorTrees": [], "sproutFrontier": ""}
_MANIFEST = "session.json"
_FILES = {"stdin": f"{FAMILY}.stdin.raw", "stdout": f"{FAMILY}.stdout.raw",
          "stderr": f"{FAMILY}.stderr.raw", "frames": f"{FAMILY}.frames.jsonl"}


@dataclass(frozen=True)
class _Candidate:
    raw: bytes
    bundles: list[BundleExpectation]
    jobs: list[dict]


def _candidate(raw: bytes, profile: bytes, height: int) -> _Candidate:
    bundles = read_block(raw, profile_bytes=profile, height=height, previous_outputs={})
    return _Candidate(raw, bundles, [{**row.job, **_NO_TREE_CONTEXT} for row in bundles])


def _original(stage: _Stage, height: int) -> bytes:
    from mixed_block_context import _raw

    return _raw(stage.corpus, stage.index[height], f"prepared signature H{height}")


def _trials(stage: _Stage, fixture: Path, profile: bytes, slots: list[dict], provider: str, witness: str):
    envelope = _original(stage, _ENVELOPE_HEIGHT)
    block, _ = _block(envelope, 0, len(envelope))
    header_end = block["header"]["location"][1]
    start, stop = block["transactions"][0]["location"]
    # Use the original header and coinbase only for block framing and height.
    # Generated transactions are component fixtures, not eligible blocks.
    wrapper = envelope[:header_end] + b"\x02" + envelope[start:stop]
    positives = {}
    for identifier, direct in zip(CASE_IDS, slots, strict=True):
        name = direct["case"].rsplit("/", 1)[0]
        retained = "height" in direct
        height = direct["height"] if retained else _ENVELOPE_HEIGHT
        index = direct.get("transactionIndex", 1)
        group = height if retained else name
        if group not in positives:
            raw = _original(stage, height) if retained else wrapper + (fixture / f"{name}.bin").read_bytes()
            positive = _candidate(raw, profile, height)
            if retained:
                plan = stage.transitions[height][3]["receipts"]
                _strict_equal(positive.jobs, [row["job"] for row in plan if row["job"]["kind"] in (11, 15)],
                              f"{identifier} original worker Action plan")
            positives[group] = positive
        positive = positives[group]
        pool, ordinal = direct["pool"], direct["ordinal"]
        selectors = [(row.job["txIndex"], row.observation["pool"]) for row in positive.bundles]
        siblings = direct.get("otherPools", [])
        _strict_equal(selectors, [(index, p) for p in ("orchard", "ironwood") if p in [pool, *siblings]],
                      f"{identifier} source pool inventory")
        target = selectors.index((index, pool))
        original = positive.bundles[target]
        observation, spans = original.observation, original.source_spans
        tx_start, tx_stop = spans["transaction"]
        sig_start, sig_stop = spans["actions"][ordinal]["signature"]
        offset = sig_start + 32
        _strict_equal(offset - tx_start, direct["offset"], f"{identifier} signature source coordinate")
        _strict_equal(positive.raw[sig_start:sig_stop].hex(), direct["originalSignature"], f"{identifier} original signature")
        negative = _candidate(positive.raw[:offset] + bytes([positive.raw[offset] ^ direct["xor"]])
                              + positive.raw[offset + 1:], profile, height)
        changed_tx = sha256(negative.raw[tx_start:tx_stop]).hexdigest()
        original_tx = sha256(positive.raw[tx_start:tx_stop]).hexdigest()
        _strict_equal(changed_tx, direct["rawSha256"], f"{identifier} independently verified negative transaction")
        if retained:
            _strict_equal(original_tx, direct["transactionSha256"], f"{identifier} retained original transaction")
        # The direct witness check verifies the aggregate proof independently of
        # Item and checks each RedPallas equation. Match all those inputs here.
        for field in ("proofVerified", "bindingVerified"):
            _strict_equal(direct[field], True, f"{identifier} independent {field}")
        _strict_equal(observation["sighash"], direct["digest"], f"{identifier} independently verified message")
        _strict_equal(observation["actions"][ordinal]["rk"], direct["rk"], f"{identifier} independently verified key")
        actions = observation["actions"].copy()
        actions[ordinal] = {**actions[ordinal], "signature": direct["changedSignature"]}
        _strict_equal(direct["verifiedSpends"], [i for i in range(len(actions)) if i != ordinal],
                      f"{identifier} independent spend equations")
        _strict_equal([row.observation for row in negative.bundles], [
            {**row.observation, "actions": actions} if i == target else row.observation
            for i, row in enumerate(positive.bundles)], f"{identifier} changed only the selected authorization")
        _strict_equal(negative.jobs, [{**job, "rawSha256": negative.jobs[target]["rawSha256"]}
                                      for job in positive.jobs], f"{identifier} fresh projected-source job identities")
        facts = {"id": identifier, "families": [FAMILY], "receiptLevel": _TIER, "executions": 1,
                 "providerSha256": provider, "directCase": direct["case"], "pool": pool, "ordinal": ordinal,
                 "height": height, "transactionIndex": index, "format": observation["format"],
                 "revision": observation["revision"], "flags": observation["flags"], "balance": observation["balance"],
                 "dummy": direct.get("dummy"), "coinbase": direct.get("coinbase", False), "otherPools": siblings,
                 "source": {"scope": "retained-block" if retained else "generated-component-envelope",
                            "framingBlockSha256": stage.index[height]["rawSha256"],
                            "originalBlockSha256": positive.jobs[target]["rawSha256"],
                            "negativeBlockSha256": negative.jobs[target]["rawSha256"],
                            "originalTransactionSha256": original_tx, "negativeTransactionSha256": changed_tx,
                            "transactionSpan": [tx_start, tx_stop], "signatureOffset": offset,
                            "txid": bytes.fromhex(direct["txid"])[::-1].hex()},
                 "independent": {"proofVerified": direct["proofVerified"], "bindingVerified": direct["bindingVerified"],
                                 "witnessExecutableSha256": witness, "verifiedSpends": direct["verifiedSpends"],
                                 "proofSha256": sha256(bytes.fromhex(observation["proof"])).hexdigest(),
                                 "instancesSha256": canonical_hash([a["instance"] for a in actions]),
                                 "bindingKey": observation["bindingKey"], "bindingSignature": observation["bindingSignature"],
                                 "message": direct["digest"], "rk": direct["rk"],
                                 "originalSignature": direct["originalSignature"], "negativeSignature": direct["changedSignature"]}}
        yield facts, positive, negative, target


def _project(native, candidate: _Candidate, facts: dict) -> dict:
    reply, frame = native.call({**_SCHEMA, "command": "project", "rawBlock": candidate.raw.hex()})
    label = facts["id"]
    require(reply.get("outcome") == "ok", f"{label}: native refused projection before Action authorization")
    block = reply["block"]
    job = candidate.jobs[0]
    fields = {key: block.get(key) for key in ("hash", "parentHash", "rawSha256", "rawSize")}
    _strict_equal(fields, {"hash": job["blockHash"], "parentHash": job["parentHash"],
                           "rawSha256": job["rawSha256"], "rawSize": len(candidate.raw)}, f"{label} original projection")
    tx = block["transactions"][facts["transactionIndex"]]
    start, stop = facts["source"]["transactionSpan"]
    _strict_equal([tx["hash"], tx["version"], tx["rawSize"]], [facts["source"]["txid"], facts["format"], stop - start],
                  f"{label} projected transaction occurrence")
    return {**fields, "frame": frame}


def _authorization(receipts: list[dict], frame: dict) -> dict:
    return {"frame": frame, "receipts": [
        {"job": row["job"], "jobSha256": canonical_hash(row["job"]),
         "ok": row["ok"], "code": row["code"], "receiptSha256": canonical_hash(row),
         "actionInputSha256": canonical_hash(row["actionAuthorization"])} for row in receipts]}


def _route(native, facts: dict, original: _Candidate, negative: _Candidate, target: int) -> dict:
    initial = _project(native, original, facts)
    baseline, first = _execute(native, original.jobs, original.bundles)
    changed = _project(native, negative, facts)
    refused, bad = _execute(native, [negative.jobs[target]], [negative.bundles[target]],
                            invalid=(facts["transactionIndex"], facts["pool"]))
    # execute stops at the first refusal. Observe an unaffected sibling under
    # the negative source's own binding, even when it follows the bad pool.
    sibling_jobs = negative.jobs[:target] + negative.jobs[target + 1:]
    sibling = None
    if sibling_jobs:
        sibling = _authorization(*_execute(native, sibling_jobs, negative.bundles[:target] + negative.bundles[target + 1:]))
    restored = _project(native, original, facts)
    retry, last = _execute(native, original.jobs, original.bundles)
    _strict_equal(retry, baseline, f"{facts['id']} same-provider healthy retry")
    return {"positive": {"projection": initial, "authorization": _authorization(baseline, first)},
            "negative": {"projection": changed, "authorization": _authorization(refused, bad), "otherPools": sibling},
            "retry": {"projection": restored, "authorization": _authorization(retry, last)}}


def _inventory(rows: list[dict], inputs: dict, exchanges: dict) -> None:
    _strict_equal([row.get("id") for row in rows], list(CASE_IDS), "prepared signature case inventory")
    for row in rows:
        identifier = row["id"]
        _strict_equal({key: value for key, value in row.items() if key != "route"}, inputs[identifier],
                      f"{identifier} baseline evidence binding")
        require(canonical_hash(row.get("route")) == exchanges[identifier], f"{identifier}: missing or substituted native exchange")


def _challenge(rows: list[dict], inputs: dict, exchanges: dict, direct: dict, omission: dict) -> list[dict]:
    first, second = rows[:2]
    route = first["route"]
    negative = route["negative"]
    changed_rows = {
        "wrong-source": {"source": second["source"]},
        "wrong-pool": {"pool": "ironwood"},
        "wrong-ordinal": {"ordinal": second["ordinal"]},
        "wrong-occurrence": {"transactionIndex": 0},
        "wrong-executable": {"providerSha256": first["independent"]["witnessExecutableSha256"]},
        "wrong-tier": {"receiptLevel": "source-association"},
        "stale-exchange": {"route": {**route, "negative": second["route"]["negative"]}},
        "projection-only": {"route": {**route, "negative": {"projection": negative["projection"]}}},
        "accepted-instead-of-refused": {"route": {**route, "negative": {**negative, "authorization": route["positive"]["authorization"]}}},
        "missing-retry": {"route": {"positive": route["positive"], "negative": negative}},
        **{f"unverified-{name}": {"independent": {**first["independent"], f"{name}Verified": False}}
           for name in ("proof", "binding")},
    }
    controls = {"missing": rows[1:], "duplicate": [first, first, *rows[2:]],
                "direct-item": [{**direct, "id": first["id"]}, *rows[1:]],
                "evidence-only-omission": [{**omission, "id": first["id"]}, *rows[1:]],
                **{name: [{**first, **delta}, *rows[1:]] for name, delta in changed_rows.items()}}
    observations = []
    for name, altered in controls.items():
        try:
            _inventory(altered, inputs, exchanges)
        except QualificationError as error:
            observations.append({"case": name, "tier": "evidence-consumer", "rejected": True, "reason": str(error)})
        else:
            raise QualificationError(f"prepared signature evidence control escaped: {name}")
    return observations


def _file_fields(artifact: dict) -> dict:
    return {key: artifact[key] for key in ("bytes", "sha256")}


def _record(root: Path, output: Path, argv: list[str], invocation: dict, artifacts: list[dict], exercise) -> dict:
    """Keep only the provider protocol and diagnostics, even if a later stage fails."""
    output.mkdir(mode=0o700)
    launches = []
    try:
        with _session(root, output, FAMILY, argv, launches, index=output / _FILES["frames"]) as native:
            exercise(native)
    finally:
        streams = {}
        for key, name in _FILES.items():
            path = output / name
            if path.is_file():
                artifact = identity(path)
                artifacts.append(artifact)
                streams[key] = {"file": name, **_file_fields(artifact)}
        manifest = {**invocation, "schemaVersion": 1, "session": FAMILY, "program": Path(argv[0]).name,
                    "captureStatus": "closed" if launches else "incomplete", "streams": streams}
        if launches:
            launch, = launches
            _strict_equal(launch["command"], argv, "prepared native invocation")
            for key in ("stdin", "stdout", "stderr"):
                _strict_equal(_file_fields(launch[key]), _file_fields(streams[key]), f"prepared {key} at capture close")
            manifest.update(requests=launch["calls"], replies=launch["replies"], providerStarts=len(launches),
                            jobsSubmitted=launch["jobsSubmitted"], receiptsObserved=launch["receiptsObserved"])
        manifest_path = output / _MANIFEST
        _dump(manifest_path, manifest)
        artifact = identity(manifest_path)
        artifacts.append(artifact)
    return _file_fields(artifact)


class _Replay:
    """Consume only complete adjacent pairs from the retained native stream."""

    def __init__(self, capture: SessionCapture):
        self.capture = capture
        self.calls = Counter()
        self.sequence = 1
        self.jobs_submitted = self.receipts_observed = 0

    def call(self, request: dict) -> tuple[dict, dict]:
        call = (self.sequence + 1) // 2
        sent, received, (req, res) = self.capture.exchange(self.sequence)
        _strict_equal(sent, _encoded(request), f"prepared replay call {call} {request['command']} request")
        reply, = records(received)
        _strict_equal(reply.get("schemaVersion"), _SCHEMA["schemaVersion"], f"prepared replay call {call} schema")
        self.sequence += 2
        self.calls[request["command"]] += 1
        return reply, {"session": FAMILY, "call": call, "responseFrames": 1,
                       "request": {"offset": req["offset"], "bytes": len(sent), "sha256": sha256(sent).hexdigest()},
                       "response": {"offset": res["offset"], "bytes": len(received), "sha256": sha256(received).hexdigest()}}

    def close(self, invocation: dict) -> None:
        reply, _ = self.call({**_SCHEMA, "command": "close"})
        _strict_equal(reply, {**_SCHEMA, "outcome": "closed"}, "prepared retained close reply")
        require(self.sequence == len(self.capture.frames) + 1, "prepared retained stream has unconsumed frames")
        for field in ("requests", "replies"):
            _strict_equal(dict(self.calls), invocation[field], f"prepared retained {field}")
        _strict_equal([self.jobs_submitted, self.receipts_observed],
                      [invocation["jobsSubmitted"], invocation["receiptsObserved"]], "prepared retained job accounting")


def _checked_file(path: Path, seal: dict) -> Path:
    require(path.is_file() and not path.is_symlink(), f"prepared capture missing regular file: {path.name}")
    _strict_equal(_file_fields(identity(path)), seal, f"prepared capture file {path.name}")
    return path


def _open_capture(output: Path, seal: dict) -> tuple[dict, _Replay]:
    path = _checked_file(output / _MANIFEST, seal)
    invocation = _strict_load(path.read_text(encoding="utf-8"), "prepared capture manifest")
    require(type(invocation) is dict, "prepared capture manifest must be an object")
    _strict_equal([invocation.get(k) for k in ("schemaVersion", "session", "captureStatus")],
                  [1, FAMILY, "closed"], "prepared closed session identity")
    _strict_equal(invocation["providerStarts"], 1, "prepared closed provider start count")
    _strict_equal(sorted(invocation["streams"]), sorted(_FILES), "prepared capture file inventory")
    paths = {}
    for key, name in _FILES.items():
        file = invocation["streams"][key]
        _strict_equal(file["file"], name, f"prepared capture {key} filename")
        paths[key] = _checked_file(output / name, _file_fields(file))
    return invocation, _Replay(SessionCapture(paths["stdin"], paths["stdout"], paths["frames"]))


def _hello(peer, profile: str, zebra: str) -> dict:
    hello, handshake = peer.call({**_SCHEMA, "command": "hello"})
    _strict_equal({key: hello.get(key) for key in ("outcome", "profileId", "profileSha256", "sourcePin")},
                  {"outcome": "ok", "profileId": LANE, "profileSha256": profile, "sourcePin": zebra},
                  "prepared native configured handshake")
    return handshake


@dataclass(frozen=True)
class _PreparedCapture:
    output: Path
    seal: dict
    trials: list[tuple[dict, _Candidate, _Candidate, int]]
    exchanges: dict[str, str]
    direct: dict
    omission: dict
    report: dict
    invocation: dict


def capture(root: Path, output: Path, fixture: Path, report: dict, stage: _Stage, witness: dict,
            artifacts: list[dict]) -> _PreparedCapture:
    """Acquire one original native session and freeze the independent case expectations."""
    from historical_native_mutation import _provider_argv

    slots = [*(row for row in report["cases"] if "ordinal" in row), *report["retainedCases"]]
    _strict_equal([row["case"] for row in slots], list(DIRECT_IDS), "direct source inventory for prepared signature jobs")
    profile_path = root / "profiles" / f"{LANE}.json"
    _, authorities = _sealed(stage, profile_path)
    profile = profile_path.read_bytes()
    provider = authorities["executables"]["canopy"]
    prefix = stage.runtime / "inputs/corpus/prefix.index.jsonl"
    prefix_id = identity(prefix)
    _strict_equal(prefix_id["sha256"], identity(stage.corpus / "prefix.index.jsonl")["sha256"], "prepared native original prefix")
    trials = list(_trials(stage, fixture, profile, slots, provider["sha256"], witness["sha256"]))
    argv = _provider_argv(Path(provider["path"]), profile_path, prefix, None)
    exchanges = {}

    def submit(native):
        _hello(native, authorities["profile"]["sha256"], authorities["zebraRevision"])
        for facts, positive, negative, target in trials:
            exchanges[facts["id"]] = canonical_hash(_route(native, facts, positive, negative, target))

    invocation = {"flags": ["--primitives", "--profile", "--prefix-index"], "profileId": LANE,
                  "provider": _file_fields(provider), "profileSha256": authorities["profile"]["sha256"],
                  "prefixSha256": prefix_id["sha256"], "contractSha256": authorities["contractSha256"],
                  "sourceSha256": authorities["stageSourceSha256"], "zebraRevision": authorities["zebraRevision"],
                  "cargoLockSha256": authorities["sdkLock"]["sha256"], "witnessSourceSha256": report["generatorSha256"]}
    seal = _record(root, output, argv, invocation, artifacts, submit)
    for artifact, executable in ((provider, True), (witness, True), (prefix_id, False), (authorities["profile"], False)):
        _strict_equal(identity(Path(artifact["path"]), executable=executable), artifact, "prepared input identity after execution")
    return _PreparedCapture(output, seal, trials, exchanges, slots[0], report["omissionControls"][0],
                            report, invocation)


def validate(captured: _PreparedCapture) -> tuple[dict, list[dict], list[dict]]:
    """Re-run the same source and receipt checks from disk, after private fixture cleanup."""
    invocation, replay = _open_capture(captured.output, captured.seal)
    handshake = _hello(replay, invocation["profileSha256"], invocation["zebraRevision"])
    trials = captured.trials
    rows = [{**facts, "route": _route(replay, facts, positive, negative, target)}
            for facts, positive, negative, target in trials]
    replay.close(invocation)
    inputs = {facts["id"]: facts for facts, *_ in trials}
    _inventory(rows, inputs, captured.exchanges)
    controls = _challenge(rows, inputs, captured.exchanges, captured.direct, captured.omission)
    jobs = sum(2 * len(positive.jobs) + len(negative.jobs) for _, positive, negative, _ in trials)
    calls = {"hello": 1, "project": 3 * len(trials), "execute": 3 * len(trials) + sum(
        len(negative.jobs) > 1 for _, _, negative, _ in trials), "close": 1}
    _strict_equal(dict(replay.calls), calls, "prepared native request/reply inventory")
    _strict_equal([replay.jobs_submitted, replay.receipts_observed], [jobs, jobs], "prepared native job accounting")
    families = {FAMILY: len(rows), CONTROLS: len(controls)}
    accounting = {"logicalCases": len(rows), "nativeProviderStarts": invocation["providerStarts"],
                  "nativeFramedRequests": sum(invocation["requests"].values()), "nativeFramedReplies": sum(invocation["replies"].values()),
                  "nativeExecuteRequests": calls["execute"], "nativeExecuteReplies": invocation["replies"]["execute"],
                  "nativeJobsSubmitted": replay.jobs_submitted, "nativeReceiptsObserved": replay.receipts_observed,
                  "semanticFamilyHits": sum(families.values())}
    artifact = captured.output / f"{FAMILY}.json"
    _dump(artifact, {"schemaVersion": 2, "scope": "prepared adapter only; no worker preparation, finalization or state installation",
                     "nativeSpendOmissionAcceptanceExecuted": False, "profileId": LANE,
                     **{key: invocation[key] for key in ("contractSha256", "sourceSha256", "zebraRevision",
                                                         "cargoLockSha256", "witnessSourceSha256")},
                     "proofAndBindingMethod": "standalone SDK proof and binding verification on the same negative transaction, with independent RedPallas equations",
                     "capture": {"file": _MANIFEST, **captured.seal}, "invocation": {**invocation, "handshake": handshake},
                     "families": families, "executionAccounting": accounting, "cases": rows, "controls": controls})
    bound = identity(artifact)
    return families, [{"id": FAMILY, "cases": rows, "receipt": bound, "executions": len(rows), "executionAccounting": accounting},
                      {"id": CONTROLS, "cases": controls, "executions": len(controls)}], [bound]
