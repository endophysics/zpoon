"""Fault and recover the real checked worker using receipts for original NU5-profile blocks."""
from __future__ import annotations

from hashlib import blake2b
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

from historical_capture import SessionCapture, records, require
from observations import identity

FAMILY = "history-worker-session-recovery"
PREFIX_END, TARGET = 8, 9  # First Heartwood cache, then a parent hash with dependent append/carry/root.
REASONS = {"cardinality": "wrongCardinality", "job-echo": "requestMismatch", "digest-width": "digestWidth"}
FAILURES = {name: "history reply check failed: Zcash.Primitives.Blake2b256.Batch.Error." + reason
            for name, reason in REASONS.items()} | {
                "parse": "history primitive reply malformed", "transport": "history primitive transport failed"}
SCHEMA = {"schemaVersion": 2}


def encoded(row):
    return (json.dumps(row, separators=(",", ":")) + "\n").encode()


def response(outcome, **fields):
    return dict(SCHEMA, outcome=outcome, **fields)


def original_prefix(capture):
    """Use only associations from the continuous accepted primary replay; skip negative probes."""
    initialize = None
    prepared = None
    blocks = []
    for number in capture.select_requests(lambda row: row["command"] in ("initialize", "prepare", "finalize")):
        raw, reply, index = capture.exchange(number)
        q, = records(raw)
        r, = records(reply)
        if q["command"] == "initialize":
            require(initialize is None and q["profileId"] == "configured-regtest-nu5" and
                    q["consensus"]["activations"]["heartwood"] == PREFIX_END and
                    r == response("initialized", height=0, blockHash=q["block"]["hash"]),
                    "expected the original configured Heartwood genesis")
            initialize = (raw, r, index)
        elif q["command"] == "prepare":
            prepared = (raw, q, r, index) if r["outcome"] == "prepared" else None
        elif r["outcome"] == "accepted":
            require(initialize is not None and prepared is not None, "accepted original has no prepare exchange")
            prep, block_request, job_response, prep_index = prepared
            previous = blocks[-1][3] if blocks else initialize[1]
            require(block_request["block"]["parentHash"] == previous["blockHash"] and
                    r["height"] == previous["height"] + 1 and r["blockHash"] == block_request["block"]["hash"] and
                    [row["job"] for row in q["receipts"]] == job_response["jobs"],
                    "original block, parent, or native receipt schedule changed")
            blocks.append((prep, job_response, raw, r, prep_index + index))
            prepared = None
            if r["height"] == TARGET + 1:
                break
    require(initialize is not None and len(blocks) == TARGET + 1, "missing accepted Heartwood prefix or successor")
    require(not any(row[3]["historyStage"]["rounds"] for row in blocks[:PREFIX_END - 1]) and
            len(blocks[PREFIX_END - 1][3]["historyStage"]["rounds"]) == 1 and
            len(blocks[TARGET - 1][3]["historyStage"]["rounds"]) > 1 and
            blocks[TARGET - 1][3]["historyStage"]["rounds"][0]["request"]["occurrence"] == 0,
            "missing retained parent round with dependent next construction")
    return initialize, blocks


def provider(fault, ledger):
    # The first parent-phase request occurs at H9. Subsequent processes see the
    # recorded fault and produce only honest replies, even to another parent phase.
    faulted = ledger.exists()
    with ledger.open("ab", buffering=0) as log:
        def record(**fields):
            log.write(encoded(fields))
        pid = os.getpid()
        record(event="start", pid=pid)
        for line in sys.stdin.buffer:
            request, = json.loads(line)
            digest = blake2b(bytes.fromhex(request["input"]), digest_size=32,
                             person=bytes.fromhex(request["personalization"])).hexdigest()
            honest = [{**request, "digest": digest}]
            if faulted or request["occurrence"] != 0:
                record(event="reply", pid=pid, request=request, reply=honest)
                sys.stdout.buffer.write(encoded(honest))
                sys.stdout.buffer.flush()
                continue
            faulted = True
            match fault:
                case "cardinality": bad = []
                case "job-echo": bad = [{**honest[0], "job": request["job"] + 1}]
                case "digest-width": bad = [{**honest[0], "digest": digest[:-2]}]
                case "parse": bad = "not-json"
                case "transport": bad = None
                case _: raise ValueError(f"unknown provider fault {fault}")
            record(event="fault", pid=pid, request=request, invalid=bad, queued=honest if bad is not None else None)
            if bad is None:
                # Emit EOF without exiting: only worker cleanup retires the process.
                os.close(sys.stdout.fileno())
                sys.stdin.buffer.read()
                return
            first = b"not-json\n" if bad == "not-json" else encoded(bad)
            payload = first + encoded(honest)
            # Both frames become readable via a single atomic pipe write.
            if len(payload) > os.fpathconf(sys.stdout.fileno(), "PC_PIPE_BUF") or os.write(sys.stdout.fileno(), payload) != len(payload):
                raise ValueError("could not enqueue the invalid frame and its honest successor atomically")


def assert_retired(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return
    raise ValueError(f"history provider process {pid} was not reaped before worker replied")


def exercise(worker, capture_path, output):
    capture = SessionCapture.at(capture_path, "primary-lean")
    tapes = [identity(p) for p in [*capture.paths.values(), capture_path / "frames/primary-lean.jsonl"]]
    executable = identity(worker, executable=True)
    initialize, blocks = original_prefix(capture)
    output.mkdir()
    result = []
    for name, reason in FAILURES.items():
        folder = output / name
        folder.mkdir()
        wrapper, ledger = folder / "provider", folder / "provider.jsonl"
        args = [sys.executable, "-B", str(Path(__file__).resolve()), "provider", name, str(ledger)]
        wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(args) + ' "$@"\n', encoding="utf-8")
        wrapper.chmod(0o755)
        supplied = identity(wrapper, executable=True)
        transcript = folder / "worker.jsonl"
        with transcript.open("xb") as log, subprocess.Popen(
                [str(worker)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                env={**os.environ, "ZPOON_HISTORY_BLAKE2B": str(wrapper)}) as child:
            def call(wire):
                child.stdin.write(wire)
                child.stdin.flush()
                frames = []
                while True:
                    frame, = records(child.stdout.readline())
                    frames.append(frame)
                    if frame["outcome"] not in ("snapshot_begin", "snapshot_page"):
                        break
                log.write(encoded({"request": records(wire)[0], "response": frames}))
                return frames if frames[0]["outcome"] == "snapshot_begin" else frames[0]

            def accept(row):
                prep, prepared, finish, expected, _ = row
                require(call(prep) == prepared, f"{name}: candidate did not prepare with its original jobs")
                accepted = call(finish)
                stage = accepted.get("historyStage", {})
                job = stage.get("job")
                require(stage.get("backend") == str(wrapper) and type(job) is int,
                        f"{name}: worker did not use this checked backend")
                baseline = expected["historyStage"]
                require({**accepted, "historyStage": baseline} == expected and
                        {**stage, "backend": baseline["backend"], "job": baseline["job"], "rounds": baseline["rounds"]} == baseline
                        and stage["rounds"] == [
                            {**old, "request": {**old["request"], "job": job},
                             "replies": [{**reply, "job": job} for reply in old["replies"]]} for old in baseline["rounds"]],
                        f"{name}: checked acceptance did not match the original candidate and hash schedule")
                return accepted

            try:
                require(call(initialize[0]) == initialize[1], f"{name}: could not replay original genesis")
                for block in blocks[:PREFIX_END]:
                    parent = accept(block)
                snapshot = encoded(dict(SCHEMA, command="snapshot"))
                before = call(snapshot)
                require(before[0]["state"]["height"] == PREFIX_END and before[0]["state"]["tip"] == parent["blockHash"]
                        and before[0]["state"]["history"] is not None and before[-1]["outcome"] == "snapshot_end",
                        "did not snapshot the complete accepted parent")
                candidate, successor = blocks[TARGET - 1:TARGET + 1]
                prep, prepared, finish, _, _ = candidate
                require(call(prep) == prepared, f"{name}: candidate did not prepare before the fault")
                observed = call(finish)
                require(observed == response("operational", reason=reason), f"{name}: unexpected failure {observed}")
                failed = records(ledger.read_bytes())
                require([row["event"] for row in failed] == ["start", "reply", "fault"] and
                        all(row["pid"] == failed[0]["pid"] for row in failed) and
                        failed[1]["request"] == parent["historyStage"]["rounds"][0]["request"] and
                        failed[-1]["request"] == {**candidate[3]["historyStage"]["rounds"][0]["request"],
                                                   "job": parent["historyStage"]["job"] + 1},
                        f"{name}: unexpected provider restart or dependent request after the fault")
                assert_retired(failed[0]["pid"])
                after = call(snapshot)
                require(after == before, f"{name}: failure changed accepted state")
                require(call(finish) == response("operational", reason="prepare required"),
                        f"{name}: failed continuation was retained")
                repair, next_block = accept(candidate), accept(successor)
                accepted_stages = [row["historyStage"] for row in (repair, next_block)]
                require([stage["job"] for stage in accepted_stages] == [failed[-1]["request"]["job"] + n for n in (1, 2)],
                        f"{name}: repair or successor reused a failed job")
                require(call(encoded(dict(SCHEMA, command="close"))) == response("closed") and child.wait() == 0,
                        f"{name}: worker did not close normally")
            finally:
                if child.poll() is None:
                    child.kill()
        later = records(ledger.read_bytes())[len(failed):]
        expected_rounds = [step for stage in accepted_stages for step in stage["rounds"]]
        require(len(later) == 1 + len(expected_rounds) and later[0]["event"] == "start" and
                later[0]["pid"] != failed[0]["pid"] and later[1:] == [
                    dict(event="reply", pid=later[0]["pid"], request=step["request"], reply=step["replies"])
                    for step in expected_rounds], f"{name}: repair and successor did not share one healthy replacement")
        require(identity(wrapper, executable=True) == supplied, f"{name}: provider wrapper changed")
        result.append(dict(id=FAMILY + "-" + name, provider=supplied, failure=observed,
                           stage=failed[-1]["request"]["stage"], failedJob=failed[-1]["request"]["job"],
                           retiredPid=failed[0]["pid"], replacementPid=later[0]["pid"],
                           queuedHonest=failed[-1]["queued"] is not None, acceptedStateUnchanged=True,
                           repair=repair, successor=next_block,
                           transcript=identity(transcript), sessions=identity(ledger)))
    require(identity(worker, executable=True) == executable and
            all(identity(Path(item["path"])) == item for item in tapes), "original input or worker identity changed")
    return dict(worker=executable, original=tapes, originalFrames=initialize[2] + [f for row in blocks for f in row[4]],
                cases=result)


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["provider", fault, ledger, "--history-lines"]:
            provider(fault, Path(ledger))
        case ["exercise", worker, capture, output]:
            print(json.dumps(exercise(Path(worker).resolve(strict=True), Path(capture).resolve(strict=True),
                                      Path(output).resolve())))
        case _:
            raise SystemExit("expected exercise WORKER CAPTURE OUTPUT or provider FAULT LEDGER --history-lines")
