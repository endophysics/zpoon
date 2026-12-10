"""Exercise original, message-sensitive Action occurrences on configured Regtest only.

The retained accepted prefix is a history assumption. The new fork is never
installed in a retained corpus; only the checked worker installs these candidates
in its disposable session. Altered jobs probe that worker's receipt association
and the native signature message separately, not consensus for altered blocks.
"""
from __future__ import annotations

from collections import Counter
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import shutil
import signal
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
from typing import TYPE_CHECKING

from historical_capture import records
from historical_v5_bytes import _strict_equal
from observations import canonical_hash, identity
from orchard_action_evidence import LANE, _check_action_plan, _one, _sealed
from orchard_action_reference import BundleExpectation, match_receipts, read_block
from orchard_action_witness import _G, _R, _redpallas
from qualification import QualificationError, require, run_process
from utxo_provenance_evidence import Corpus, check_snapshot
from utxo_provenance_reference import Coin, Trace, replay_original

if TYPE_CHECKING:
    from mixed_block_context import _Stage

_PREFIX = "orchard-action-context-"
_PARENT = 421
_TX = 2
_SCHEMA = {"schemaVersion": 2}
_SNAPSHOT = {**_SCHEMA, "command": "snapshot"}
_ASSOCIATION = {**_SCHEMA, "outcome": "operational", "reason": "receipt coverage failed"}
_NATIVE_TIER = "native-action-authorization"
_OWNERSHIP_TIER = "finalize-receipt-association"
_MUTANT = _PREFIX + "consumption-mutant"
_ACCEPTED = _PREFIX + "accepted"
_NATIVE = _PREFIX + "native-refusal"
_OWNERSHIP = _PREFIX + "ownership-refusal"
_RETRY = _PREFIX + "same-worker-retry"
_CONTROLS = _PREFIX + "evidence-controls"
FAMILIES = frozenset({_ACCEPTED, _NATIVE, _OWNERSHIP, _RETRY, _MUTANT, _CONTROLS})
_VARIANTS = ("amount", "script", "order", "duplicate", "same-block-to-parent")
_NEGATIVE_CONTROLS = ("missing", "stale", "duplicate", "copied-context", "wrong-family")


@dataclass(frozen=True)
class _Fixture:
    height: int
    name: str
    version: int
    pools: tuple[str, ...]

    def case(self, suffix: str) -> str:
        return f"{_PREFIX}{self.name}-{suffix}"

    @property
    def pool(self) -> str:
        return self.pools[-1]

    @property
    def relative(self) -> str:
        return f"blocks/{self.height:010}.raw"


_FIXTURES = (_Fixture(422, "orchard-v5", 5, ("orchard",)),
             _Fixture(423, "ironwood-v6", 6, ("orchard", "ironwood")))
_CASE_FAMILIES = {**{item.case("accepted"): [_ACCEPTED, _RETRY] for item in _FIXTURES},
                  **{item.case(name): [_NATIVE, _OWNERSHIP] for item in _FIXTURES for name in _VARIANTS},
                  _MUTANT: [_MUTANT]}
CASE_IDS = frozenset({*_CASE_FAMILIES, *(_PREFIX + "evidence-" + name for name in _NEGATIVE_CONTROLS)})


@dataclass(frozen=True)
class _Candidate:
    fixture: _Fixture
    raw: bytes
    artifact: dict


def _generated(directory: Path) -> tuple[dict, list[_Candidate]]:
    from mixed_block_context import _load

    index = directory / "context.json"
    require(not directory.is_symlink() and index.is_file() and not index.is_symlink(),
            "Action context manifest is not a local regular file")
    report = _load(index, "generated Action context manifest")
    require(type(report.get("blocks")) is list and len(report["blocks"]) == len(_FIXTURES),
            "generated Action context block inventory differs")
    candidates = []
    entries = []
    require(not (directory / "blocks").is_symlink(), "generated blocks directory is a symlink")
    for fixture in _FIXTURES:
        path = directory / fixture.relative
        require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= 2_000_000,
                f"generated Action candidate H{fixture.height} is not a bounded regular file")
        raw = path.read_bytes()
        entries.append({"height": fixture.height, "file": fixture.relative, "rawSha256": sha256(raw).hexdigest()})
        candidates.append(_Candidate(fixture, raw, identity(path)))
    _strict_equal(report, {"schemaVersion": 1, "parentHeight": _PARENT, "blocks": entries},
                  "generated Action context schema, consecutive heights and raw identities")
    require(len({row["rawSha256"] for row in entries}) == len(entries), "generated Action candidate bytes alias")
    return identity(index), candidates


def _output(coin: Coin) -> dict:
    return {"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}


def _variants(previous: list[dict], parent: dict, max_money: int) -> dict[str, list[dict]]:
    first, second = previous
    require(first["value"] != second["value"] and first["scriptPubKey"] != second["scriptPubKey"],
            "context inputs must distinguish both amount and script")
    require(parent not in previous and parent["value"] != first["value"] and
            parent["scriptPubKey"] != first["scriptPubKey"], "parent substitute does not separate both source fields")
    amount = first["value"] + (1 if first["value"] < max_money else -1)
    return {"amount": [{**first, "value": amount}, second],
            "script": [{**first, "scriptPubKey": second["scriptPubKey"]}, second],
            "order": [second, first], "duplicate": [first, first], "same-block-to-parent": [parent, second]}


def _signatures(bundle: BundleExpectation) -> dict:
    data = bundle.observation
    message = data["sighash"]
    return {"spend": [_redpallas(row["rk"], _G, message, row["signature"]) for row in data["actions"]],
            "binding": _redpallas(data["bindingKey"], _R, message, data["bindingSignature"])}


@dataclass(frozen=True)
class _Model:
    candidate: _Candidate
    source: dict
    origins: dict
    substitute: dict
    bundles: list[BundleExpectation]
    altered: dict[str, BundleExpectation]


def _model(candidate: _Candidate, trace: Trace, profile: bytes, *, maturity: int, max_money: int) -> _Model:
    fixture = candidate.fixture
    height, pool = fixture.height, fixture.pool
    block = trace.blocks[height]
    source = block.record(height)
    require(source["rawSha256"] == candidate.artifact["sha256"] and len(block.transactions) == 3,
            "generated context expected exactly coinbase, creator, and Action transaction")
    tx = block.transactions[_TX]
    require(not tx.coinbase and tx.version == fixture.version and not block.transactions[1].coinbase,
            "generated ordinary contextual transaction has wrong occurrence or format")
    coins = trace.contexts[height, _TX]
    require(len(coins) == 2 and coins[0].origin[:3] == (height, 1, 1) and coins[1].origin[0] < height,
            "expected ordered earlier-in-block and parent input origins")
    _strict_equal([coin.point for coin in coins], list(tx.inputs), "original ordered outpoints")
    previous = [_output(coin) for coin in coins]
    available = {coin.point for coin in trace.at((height, _TX, 0, 0))}
    substitute = next((coin for coin in trace.boundary(height - 1)
                       if coin.point in available and coin.point not in tx.inputs
                       and (not coin.coinbase or coin.origin[0] + maturity <= height)
                       and coin.output[0] != coins[0].output[0] and coin.output[1] != coins[0].output[1]
                       and coin.output != coins[1].output), None)
    require(substitute is not None, "no distinct live, mature parent substitute at the original input cut")
    bundles = read_block(candidate.raw, profile_bytes=profile, height=height, previous_outputs={_TX: previous})
    _strict_equal([(row.job["txIndex"], row.observation["pool"], row.observation["format"], row.observation["revision"])
                   for row in bundles], [(_TX, pool, fixture.version, "postNu63") for pool in fixture.pools],
                  "generated contextual Action inventory")
    balances = [row.observation["balance"] for row in bundles]
    require(balances == [0] if fixture.version == 5 else balances[0] > 0 > balances[1],
            "generated contextual pool balances do not distinguish present-zero V5 and dual-pool V6")
    for row in bundles:
        _strict_equal(row.source_spans["transaction"], list(tx.interval), "exact original Action span")
        _strict_equal(row.job["previousOutputs"], previous, "ordered previous-output vectors for each pool")
        _strict_equal(_signatures(row), {"spend": [True] * len(row.observation["actions"]), "binding": True},
                      "independent RedPallas equations on the original digest")
    target = bundles[-1]
    altered = {}
    for variant, vector in _variants(previous, _output(substitute), max_money).items():
        changed = read_block(candidate.raw, profile_bytes=profile, height=height, previous_outputs={_TX: vector})[-1]
        _strict_equal(changed.job, {**target.job, "previousOutputs": vector}, f"{variant} job delta")
        require(changed.observation["pool"] == pool and changed.observation["sighash"] != target.observation["sighash"],
                f"{variant}: independently computed message did not change")
        _strict_equal(changed.observation, {**target.observation, "sighash": changed.observation["sighash"]},
                      f"{variant} changed only the message, not original proof, public inputs or signatures")
        _strict_equal(_signatures(changed), {"spend": [False] * len(changed.observation["actions"]), "binding": False},
                      f"{variant} independent RedPallas separation")
        altered[variant] = changed
    require(len({entry.observation["sighash"] for entry in altered.values()}) == len(_VARIANTS),
            "two distinct Action context variants produced the same digest")
    return _Model(candidate, source, trace.context(height, _TX),
                  {"coin": substitute.record(), "origin": trace.origin(substitute)}, bundles, altered)


def _encoded(row: dict) -> bytes:
    return (json.dumps(row, separators=(",", ":")) + "\n").encode()


class _Session:
    """Bounded JSONL exchanges and exact wire offsets for the real selected binaries."""

    def __init__(self, process, request, response, label, index):
        self.process, self.request, self.response, self.label = process, request, response, label
        self.index = index
        self.sequence = 0
        self.pending = bytearray()
        self.calls = Counter()
        self.replies = Counter()
        self.jobs_submitted = self.receipts_observed = 0
        os.set_blocking(process.stdin.fileno(), False)

    def _line(self, deadline: float) -> bytes:
        while True:
            end = self.pending.find(b"\n")
            if end >= 0:
                line = bytes(self.pending[:end + 1])
                del self.pending[:end + 1]
                return line
            remaining = deadline - monotonic()
            require(len(self.pending) < 64 * 1024**2 and remaining > 0
                    and select.select([self.process.stdout], [], [], remaining)[0],
                    f"{self.label}: incomplete response before frame bound or deadline")
            chunk = os.read(self.process.stdout.fileno(), 65536)
            require(chunk, f"{self.label}: EOF in response")
            self.pending.extend(chunk)

    def _index(self, direction: str, offset: int, line: bytes) -> None:
        if self.index is not None:
            self.sequence += 1
            self.index.write(_encoded({"direction": direction, "sequence": self.sequence, "offset": offset,
                                       "bytes": len(line) - 1, "sha256": sha256(memoryview(line)[:-1]).hexdigest()}))

    def call(self, request: dict | bytes) -> tuple[dict | list[dict], dict]:
        if isinstance(request, bytes):
            wire = request
            request, = records(wire)
        else:
            wire = _encoded(request)
        self.calls[request["command"]] += 1
        req_at, res_at = self.request.tell(), self.response.tell()
        self.request.write(wire)
        deadline = monotonic() + 60
        sending = memoryview(wire)
        fd = self.process.stdin.fileno()
        while sending:
            remaining = deadline - monotonic()
            require(remaining > 0 and select.select([], [fd], [], remaining)[1],
                    f"{self.label}: request deadline exceeded")
            try:
                written = os.write(fd, sending[:65536])
            except BlockingIOError:
                continue
            sending = sending[written:]
        self._index("request", req_at, wire)
        digest = sha256()
        frames = []
        while True:
            line = self._line(deadline)
            self._index("response", self.response.tell(), line)
            self.response.write(line)
            digest.update(line)
            frame, = records(line)
            require(type(frame.get("schemaVersion")) is int and frame["schemaVersion"] == 2,
                    f"{self.label}: wrong frame schema")
            frames.append(frame)
            if frame.get("outcome") not in ("snapshot_begin", "snapshot_page"):
                break
        snapshot = request["command"] == "snapshot"
        require((snapshot and frames[0]["outcome"] == "snapshot_begin" and frames[-1]["outcome"] == "snapshot_end")
                or (not snapshot and len(frames) == 1), f"{self.label}: unexpected response framing")
        self.replies[request["command"]] += 1
        return (frames if snapshot else frames[0]), {"session": self.label, "call": sum(self.calls.values()),
            "request": {"offset": req_at, "bytes": len(wire), "sha256": sha256(wire).hexdigest()},
            "response": {"offset": res_at, "bytes": self.response.tell() - res_at, "sha256": digest.hexdigest()},
            "responseFrames": len(frames)}


@contextmanager
def _session(root: Path, output: Path, label: str, argv: list[str], launches: list[dict], *, env=None, index=None):
    paths = {stream: output / f"{label}.{stream}.raw" for stream in ("stdin", "stdout", "stderr")}
    with ((index.open("xb") if index is not None else nullcontext()) as frame_index,
          paths["stdin"].open("xb") as request, paths["stdout"].open("xb") as response,
          paths["stderr"].open("xb") as error,
          subprocess.Popen(argv, cwd=root, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                           stderr=error, start_new_session=True) as process):
        session = _Session(process, request, response, label, frame_index)
        try:
            yield session
            closed, _ = session.call({**_SCHEMA, "command": "close"})
            _strict_equal(closed, {**_SCHEMA, "outcome": "closed"}, f"{label} closed normally")
            try:
                status = process.wait(timeout=10)
            except subprocess.TimeoutExpired as error:
                raise QualificationError(f"{label}: did not exit after close") from error
            require(status == 0 and not session.pending and not process.stdout.read(1),
                    f"{label}: nonzero exit or trailing response data")
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
    launches.append({"label": label, "command": argv, "pid": process.pid, "calls": dict(session.calls),
                     "replies": dict(session.replies),
                     "jobsSubmitted": session.jobs_submitted, "receiptsObserved": session.receipts_observed,
                     **{stream: identity(path) for stream, path in paths.items()}})


def _restore(worker: _Session, stage: _Stage) -> None:
    initialize = stage.transitions[0]
    _strict_equal(worker.call(initialize[0])[0], initialize[5], "restored original genesis")
    for height in range(1, _PARENT + 1):
        prepare, _, finalize, final_request, _, expected = stage.transitions[height]
        prepared, _ = worker.call(prepare)
        _strict_equal(prepared, {**_SCHEMA, "outcome": "prepared",
                                 "jobs": [row["job"] for row in final_request["receipts"]]}, f"restored H{height} plan")
        restored, _ = worker.call(finalize)
        # The retained worker also attempted controls. History transport jobs
        # are allocated per attempt, not part of the installed state.
        _strict_equal({key: value for key, value in restored.items() if key != "historyStage"},
                      {key: value for key, value in expected.items() if key != "historyStage"}, f"restored H{height} acceptance")
        for field in ("mode", "backend", "profileSha256", "height", "blockHash", "parentHash", "rawSha256"):
            _strict_equal(restored.get("historyStage", {}).get(field), expected.get("historyStage", {}).get(field),
                          f"restored H{height} checked history {field}")


def _project(native: _Session, model: _Model) -> tuple[dict, dict]:
    response, frame = native.call({**_SCHEMA, "command": "project", "rawBlock": model.candidate.raw.hex()})
    require(response.get("outcome") == "ok", "native did not project original generated candidate")
    block = response["block"]
    _strict_equal({**{key: block.get(key) for key in ("parentHash", "rawSha256")}, "blockHash": block.get("hash")},
                  {key: model.source[key] for key in ("parentHash", "rawSha256", "blockHash")}, "native source projection")
    return block, frame


def _execute(native: _Session, jobs: list[dict], expected: list[BundleExpectation], *,
             invalid: tuple[int, str] | None = None) -> tuple[list[dict], dict]:
    response, frame = native.call({**_SCHEMA, "command": "execute", "jobs": jobs})
    receipts = response.get("receipts")
    require(response.get("outcome") == "ok" and type(receipts) is list and len(receipts) == len(jobs),
            "Action native reply is not the expected complete ordered schedule")
    _strict_equal([row.get("job") for row in receipts], jobs, "native exact job echoes")
    match_receipts(expected, receipts, invalid_action=invalid)
    _strict_equal([row.get("ok") for row in receipts], [invalid is None] * len(jobs), "native verification verdicts")
    native.jobs_submitted += len(jobs)
    native.receipts_observed += len(receipts)
    return receipts, frame


def _proof_digest(bundle: BundleExpectation) -> str:
    return sha256(bytes.fromhex(bundle.observation["proof"])).hexdigest()


def _binding(model: _Model, bundle: BundleExpectation) -> dict:
    return {"source": model.source, "transactionId": model.origins["transactionId"],
            "pool": bundle.observation["pool"], "format": bundle.observation["format"],
            "previousOutputs": bundle.job["previousOutputs"], "expectedDigest": bundle.observation["sighash"],
            "proofSha256": _proof_digest(bundle)}


def _route(worker: _Session, native: _Session, model: _Model, corpus: Corpus, received_at: int,
           before: list[dict], cases: list[dict]) -> tuple[list[dict], dict]:
    fixture = model.candidate.fixture
    projection, projected = _project(native, model)
    prepared, prep = worker.call({**_SCHEMA, "command": "prepare", "block": projection, "receivedAt": received_at})
    require(prepared.get("outcome") == "prepared",
            f"original generated H{fixture.height} did not prepare: {prepared.get('outcome')}/{prepared.get('reason')}")
    jobs = prepared["jobs"]
    _check_action_plan(jobs, model.bundles, fixture.name)
    target = model.bundles[-1]
    job = _one((job for job in jobs if (job["kind"], job["txIndex"]) == (target.job["kind"], _TX)), fixture.name)
    original_index = jobs.index(job)
    healthy, baseline = _execute(native, jobs, model.bundles)
    require(healthy[original_index]["actionAuthorization"]["sighash"] == target.observation["sighash"],
            "baseline receipt did not observe the selected original message")
    parent_digest = canonical_hash(before)
    refusals = []
    for variant, expectation in model.altered.items():
        changed_job = {**job, "previousOutputs": expectation.job["previousOutputs"]}
        require(changed_job != job, f"{variant}: did not change the prepared previous-output vector")
        [receipt], direct = _execute(native, [changed_job], [expectation], invalid=(_TX, fixture.pool))
        # Send the honest negative as the last member of the exact preceding
        # successful prefix. Its context echo is the sole job mismatch, so it
        # must not count as a native consensus refusal of the prepared job.
        observed, refused = worker.call({**_SCHEMA, "command": "finalize",
                                        "receipts": [*healthy[:original_index], receipt]})
        _strict_equal(observed, _ASSOCIATION, f"{variant} finalizer ownership refusal")
        unchanged, captured = worker.call(_SNAPSHOT)
        _strict_equal(unchanged, before, f"{variant} unchanged full parent snapshot")
        identifier = fixture.case(variant)
        refusals.append(identifier)
        cases.append({"id": identifier, "families": _CASE_FAMILIES[identifier], "executions": 1,
                      "nativeSubmissions": 1, "nativeReplies": 1,
                      **_binding(model, expectation), "baselineDigest": target.observation["sighash"],
                      "observedDigest": receipt["actionAuthorization"]["sighash"],
                      "preparedJobSha256": canonical_hash(job), "submittedJobSha256": canonical_hash(changed_job),
                      "parentSubstitute": model.substitute if variant == "same-block-to-parent" else None,
                      "independentSignatures": _signatures(expectation),
                      "native": {"expectedTier": _NATIVE_TIER, "observedTier": _NATIVE_TIER,
                                 "ok": receipt["ok"], "code": receipt["code"], "frame": direct},
                      "ownership": {"expectedTier": _OWNERSHIP_TIER, "observedTier": _OWNERSHIP_TIER,
                                    "reply": observed, "frame": refused},
                      "unchangedParent": {"sha256": parent_digest, "frame": captured}})
    retry, verified = _execute(native, jobs, model.bundles)
    _strict_equal(retry, healthy, "same native session healthy retry receipts")
    verdict, finalized = worker.call({**_SCHEMA, "command": "finalize", "receipts": retry})
    _strict_equal({key: verdict.get(key) for key in ("schemaVersion", "outcome", "height", "blockHash")},
                  {**_SCHEMA, "outcome": "accepted", "height": fixture.height,
                   "blockHash": model.source["blockHash"]}, "healthy same-worker retry installed original candidate")
    history = verdict.get("historyStage", {})
    _strict_equal({key: history.get(key) for key in ("mode", "profileSha256", *model.source)},
                  {"mode": "zip221-checked-v1", "profileSha256": corpus.profile_sha256, **model.source},
                  "checked history stages bind candidate and parent")
    installed, snap = worker.call(_SNAPSHOT)
    state = check_snapshot(installed, corpus, fixture.height)
    identifier = fixture.case("accepted")
    cases.append({"id": identifier, "families": _CASE_FAMILIES[identifier], "executions": 1,
                  "nativeSubmissions": 2, "nativeReplies": 2,
                  **_binding(model, target), "observedDigest": retry[original_index]["actionAuthorization"]["sighash"],
                  "origins": model.origins,
                  "bundles": [{**_binding(model, bundle), "sourceSpans": bundle.source_spans,
                               "balance": bundle.observation["balance"], "independentSignatures": _signatures(bundle)}
                              for bundle in model.bundles], "raw": model.candidate.artifact,
                  "receivedAt": received_at, "headerTime": projection["time"],
                  "parentSnapshotSha256": parent_digest, "installedSnapshotSha256": canonical_hash(installed),
                  "installedPrefixSha256": state["state"]["prefixSha256"], "retryAfter": refusals,
                  "frames": {"project": projected, "prepare": prep, "baseline": baseline,
                             "retry": verified, "finalize": finalized, "installed": snap}})
    return installed, job


def _option(stage: _Stage, flag: str) -> Path:
    argv = stage.observation["command"]
    offset = _one((i for i, value in enumerate(argv) if value == flag), flag)
    return Path(argv[offset + 1]).resolve(strict=True)


def _consumption_mutant(root: Path, output: Path, model: _Model, job: dict, native: Path, profile: Path,
                        prefix: Path, hello: dict, launches: list[dict]) -> tuple[dict, list[dict]]:
    from historical_mutation import Edit, isolated_rust
    from historical_native_mutation import SOURCE, _build_candidate, _provider_argv

    original = "        let sighash = transaction\n            .sighash(upgrade, HashType::ALL, previous, None)"
    edit = Edit(SOURCE, "    fn verify_action_bundle(", original,
                "        let mut previous = previous;\n        Arc::make_mut(&mut previous).reverse();\n" + original)
    output.mkdir()
    commands = []
    evidence = {"id": _MUTANT, "families": _CASE_FAMILIES[_MUTANT], "executions": 1,
                "nativeSubmissions": 1, "nativeReplies": 1,
                **_binding(model, model.bundles[-1]), "declaration": "Session::verify_action_bundle",
                "semanticFault": "Reverse the consumed transparent previous outputs after the existing count check."}
    with TemporaryDirectory(prefix="isolated-", dir=output) as temp:
        with isolated_rust(root, Path(temp), (edit,), evidence) as (source, target):
            compiled = _build_candidate(source, target, native, output, commands)
            # Keep the exact executed executable identity and patch in local evidence,
            # not the copied vendor/cache trees.
            program = output / compiled.name
            compiled.replace(program)
            patch = output / "mutation.diff"
            shutil.copyfile(evidence["patch"]["path"], patch)
            evidence.update(executable=identity(program, executable=True), patch=identity(patch))
            with _session(root, output, "native-consumption-mutant", _provider_argv(program, profile, prefix, None), launches) as mutant:
                _strict_equal(mutant.call({**_SCHEMA, "command": "hello"})[0], hello, "isolated mutant provider hello")
                _, project = _project(mutant, model)
                # The exact legitimate job goes over the wire. Only the isolated
                # verifier's consumed message uses the independently reversed vector.
                expected = replace(model.altered["order"], job=model.bundles[-1].job)
                [receipt], execution = _execute(mutant, [job], [expected], invalid=(_TX, model.candidate.fixture.pool))
    evidence.update(expectedTier=_NATIVE_TIER, observedTier=_NATIVE_TIER, code=receipt["code"],
                    expectedReorderedDigest=expected.observation["sighash"],
                    observedDigest=receipt["actionAuthorization"]["sighash"],
                    unchangedJobSha256=canonical_hash(job), frames={"project": project, "execute": execution},
                    commands=[*commands, launches[-1]])
    return evidence, [evidence["patch"], evidence["executable"],
                      *(command[stream] for command in commands for stream in ("stdout", "stderr"))]


def _inventory(rows: list[dict], bindings: dict[str, dict]) -> None:
    ids = [row.get("id") for row in rows]
    require(set(ids) == set(_CASE_FAMILIES) and len(ids) == len(set(ids)) and set(bindings) == set(_CASE_FAMILIES),
            "Action context case missing, unexpected or duplicate")
    for row in rows:
        identifier = row["id"]
        _strict_equal(row.get("families"), _CASE_FAMILIES[identifier], f"{identifier} family")
        _strict_equal({key: row.get(key) for key in bindings[identifier]}, bindings[identifier], f"{identifier} occurrence/context")


def _challenge(rows: list[dict], bindings: dict[str, dict], stale_source: dict) -> list[dict]:
    baseline = _FIXTURES[0].case("accepted")
    index = next(i for i, row in enumerate(rows) if row["id"] == baseline)
    original = rows[index]
    foreign = _one((row for row in rows if row["id"] == _FIXTURES[1].case("accepted")), "foreign case")
    controls = []
    for name in _NEGATIVE_CONTROLS:
        if name == "missing":
            changed = [*rows[:index], *rows[index + 1:]]
            expected = "case missing, unexpected or duplicate"
        elif name == "duplicate":
            changed = [*rows, original]
            expected = "case missing, unexpected or duplicate"
        else:
            overrides = {"stale": {"source": stale_source},
                         "copied-context": {key: foreign[key]
                                            for key in ("previousOutputs", "expectedDigest", "observedDigest")},
                         "wrong-family": {"families": _CASE_FAMILIES[_MUTANT]}}[name]
            changed = [*rows[:index], {**original, **overrides}, *rows[index + 1:]]
            expected = "family" if name == "wrong-family" else "occurrence/context"
            require(changed[index] != original, f"{name} evidence challenge did not change the observation")
        try:
            _inventory(changed, bindings)
        except QualificationError as error:
            require(expected in str(error), f"{name}: unrelated evidence rejection: {error}")
            controls.append({"id": _PREFIX + "evidence-" + name, "families": [_CONTROLS], "executions": 1,
                             "expectedTier": expected, "observedTier": expected, "diagnostic": str(error)})
        else:
            raise QualificationError(f"{name}: Action context omission control escaped")
    return controls


def run(root: Path, output: Path, arguments, stage: _Stage) -> tuple[dict, list[dict], list[dict]]:
    from historical_native_mutation import _provider_argv
    from mixed_block_context import _dump, _raw, _snapshot_frames

    require(stage.lane == LANE and stage.profile["network"]["kind"] == "configured_regtest"
            and stage.corpus.resolve() == (Path(arguments.inputs) / "corpora/nu63").resolve(),
            "Action context qualification is restricted to the configured NU6.3 Regtest fixture")
    output.mkdir(parents=True)
    profile_path = _option(stage, "--profile")
    inputs, authorities = _sealed(stage, profile_path)
    native = Path(authorities["executables"]["canopy"]["path"])
    worker = Path(authorities["executables"]["worker"]["path"])
    backend = identity(Path(stage.transitions[_PARENT][5]["historyStage"]["backend"]), executable=True)
    require(backend in stage.observation["executables"], "checked history backend was not sealed by the stage")
    prefix = stage.runtime / "inputs/corpus/prefix.index.jsonl"
    prefix_identity = identity(prefix)
    require(prefix_identity["sha256"] == identity(stage.corpus / "prefix.index.jsonl")["sha256"],
            "native prefix does not bind the retained original corpus")
    generator = identity(Path(arguments.action_context_generator), executable=True)
    inputs.extend((backend, prefix_identity, generator))
    generated = output / "generated"
    commands, launches, artifacts, cases = [], [], [], []
    run_process(root, output, "generate-action-context", [generator["path"], "--action-context", str(profile_path),
                str(stage.corpus), str(generated)], commands, timeout=600)
    manifest, candidates = _generated(generated)
    artifacts.extend((manifest, *(item.artifact for item in candidates),
                      *(commands[0][stream] for stream in ("stdout", "stderr"))))
    consensus = stage.profile["consensus"]
    maturity, max_money = (consensus["subsidy"][key] for key in ("coinbaseMaturity", "maxMoney"))

    def originals():
        for height in range(_PARENT + 1):
            row = stage.index[height]
            raw = _raw(stage.corpus, row, f"Action context H{height}")
            inputs.append({"path": str((stage.corpus / row["path"]).resolve()), "bytes": len(raw), "sha256": row["rawSha256"]})
            yield raw
        for candidate in candidates:
            require(candidate.artifact["sha256"] != stage.index[candidate.fixture.height]["rawSha256"],
                    "generated Action context aliases the retained original at that height")
            yield candidate.raw

    trace = replay_original(originals(), genesis=bytes.fromhex(consensus["genesis"]["rawHex"]),
                            maturity=maturity, max_money=max_money)
    corpus = Corpus(LANE, stage.manifest["profileSha256"], identity(stage.corpus / "manifest.json")["sha256"],
                    consensus["activations"], trace, {})
    profile = profile_path.read_bytes()
    models = [_model(candidate, trace, profile, maturity=maturity, max_money=max_money) for candidate in candidates]
    bindings = {}
    for model in models:
        fixture = model.candidate.fixture
        bindings.update({identifier: {**_binding(model, bundle), "observedDigest": bundle.observation["sighash"]}
                         for identifier, bundle in ((fixture.case("accepted"), model.bundles[-1]), *(
                             (fixture.case(name), bundle) for name, bundle in model.altered.items()))})
    bindings[_MUTANT] = {**_binding(models[0], models[0].bundles[-1]),
                        "observedDigest": models[0].altered["order"].observation["sighash"]}
    with (_session(root, output, "checked-worker", [str(worker)], launches,
                   env={**os.environ, "ZPOON_HISTORY_BLAKE2B": backend["path"]}) as checked,
          _session(root, output, "native", _provider_argv(native, profile_path, prefix, None), launches) as provider):
        hello, hello_frame = provider.call({**_SCHEMA, "command": "hello"})
        _strict_equal({key: hello.get(key) for key in ("outcome", "profileId", "profileSha256", "sourcePin")},
                      {"outcome": "ok", "profileId": LANE, "profileSha256": corpus.profile_sha256,
                       "sourcePin": authorities["zebraRevision"]}, "native configured historical handshake")
        _restore(checked, stage)
        before, parent_frame = checked.call(_SNAPSHOT)
        _strict_equal(before, _snapshot_frames(stage, _PARENT, "context captured parent"),
                      "exact restored complete accepted H421 parent")
        check_snapshot(before, corpus, _PARENT)
        installed = before
        for model in models:
            installed, job = _route(checked, provider, model, corpus, stage.manifest["receivedAt"], installed, cases)
            if model is models[0]:
                first_job = job
    primary = _one((case for case in cases if case["id"] == _FIXTURES[0].case("accepted")), "primary contextual case")
    primary["commands"] = [*commands, *launches]
    mutant, mutant_artifacts = _consumption_mutant(root, output / _MUTANT, models[0], first_job, native, profile_path,
                                                   prefix, hello, launches)
    cases.append(mutant)
    artifacts.extend(mutant_artifacts)
    _inventory(cases, bindings)
    stale = stage.index[_FIXTURES[0].height]
    stale_source = {"height": stale["height"], "blockHash": stale["blockHash"], "rawSha256": stale["rawSha256"],
                    "parentHash": stage.index[stale["height"] - 1]["blockHash"]}
    cases.extend(_challenge(cases, bindings, stale_source))
    families = dict(Counter(family for row in cases for family in row["families"]))
    require(set(families) == FAMILIES and {row["id"] for row in cases} == CASE_IDS,
            "Action context required evidence identities differ")
    submitted = sum(row["calls"].get("execute", 0) for row in launches)
    observed = sum(row["replies"].get("execute", 0) for row in launches)
    require(submitted == observed == sum(row.get("nativeSubmissions", 0) for row in cases)
            == sum(row.get("nativeReplies", 0) for row in cases), "Action context native execution accounting differs")
    native_jobs = sum(row["jobsSubmitted"] for row in launches)
    native_receipts = sum(row["receiptsObserved"] for row in launches)
    direct_starts = sum("calls" not in process for row in cases for process in row.get("commands", []))
    require(native_jobs == native_receipts >= submitted, "Action context native job and receipt accounting differs")
    execution = {"logicalCases": len(cases), "nativeExecuteRequests": submitted, "nativeExecuteReplies": observed,
                 "nativeJobsSubmitted": native_jobs, "nativeReceiptsObserved": native_receipts,
                 "framedSessionStarts": len(launches), "nativeProviderStarts": len(launches) - 1,
                 "directProcessStarts": direct_starts, "semanticFamilyHits": sum(families.values())}
    primary["executionAccounting"] = execution
    require(all(identity(Path(item["path"])) == item for item in inputs), "borrowed Action context input changed")
    artifacts.extend(row[stream] for row in launches for stream in ("stdin", "stdout", "stderr"))
    report = output / "orchard-action-context-evidence.json"
    _dump(report, {"schemaVersion": 1, "scope": "generated candidates on captured configured Regtest parent; no altered block admission",
                   "authorities": authorities, "borrowedInputs": inputs, "parent": trace.blocks[_PARENT].record(_PARENT),
                   "generator": commands[0], "manifest": manifest, "launches": launches,
                   "parentFrame": parent_frame, "nativeHelloFrame": hello_frame, "families": families, "cases": cases,
                   "executionAccounting": execution})
    return families, cases, [*artifacts, identity(report)]
