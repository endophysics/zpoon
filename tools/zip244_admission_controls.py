#!/usr/bin/env python3
"""Exercise bounded streaming admission of the compiled ZIP 244 Lean probe.

The report captures complete JSONL requests and responses, the oversized raw frame,
and every primitive batch that crossed the recording wrapper.  The wrapper delegates
to the supplied pinned backend; it never computes a substitute digest.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import select
import shlex
import subprocess
import sys
import time
from typing import Any

from observations import identity

Json = dict[str, Any]
TARGET = "historical_v5_digest_probe"
GATE = "zip244-admission-controls"
SCOPE = ("compiled Lean ZIP 244 JSONL framing and pre-decode admission; request/resource refusal "
         "is distinct from transaction validity and primitive truth")

REQUEST_LINE_BYTES = 16 * 1024 * 1024
SOURCE_HEX_BYTES = 4_000_000
PREVIOUS_OUTPUTS = 48_780
SCRIPT_BYTES = 2_000_000
CONTEXT_SCRIPT_BYTES = 4_000_000
CONTROL_REQUEST_LINE_BYTES = 65_536
CONTROL_SOURCE_HEX_BYTES = 16_000
CONTROL_PREVIOUS_OUTPUTS = 4
CONTROL_SCRIPT_BYTES = 8_000
CONTROL_CONTEXT_SCRIPT_BYTES = 16_000
VALID_V5_SOURCE = bytes.fromhex("050000800a27a726b4d0d6c240302010d4c3b2a10000000000")
BUILD_TIMEOUT_SECONDS = 90
STREAM_TIMEOUT_SECONDS = 8
BACKEND_TIMEOUT_SECONDS = 20

CASE_IDS = (
    "zip244-admission-response-before-eof",
    "zip244-admission-line-limit",
    "zip244-admission-source-limit",
    "zip244-admission-script-limit",
    "zip244-admission-script-total-limit",
    "zip244-admission-context-limit",
    "zip244-admission-malformed-then-valid",
    "zip244-admission-no-primitive-exchange",
)


class AdmissionError(ValueError):
    pass


def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise AdmissionError(detail)


def _json_bytes(value: Json, *, terminator: bytes = b"\n") -> bytes:
    return json.dumps(value, separators=(",", ":"), allow_nan=False).encode("utf-8") + terminator


def _write_json(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as out:
        json.dump(value, out, indent=2, sort_keys=True)
        out.write("\n")


def _build(root: Path, output: Path, lake: str) -> Json:
    command = [lake, "build", TARGET]
    stdout, stderr = output / "build.stdout.log", output / "build.stderr.log"
    started = time.monotonic()
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            status = subprocess.run(command, cwd=root / "lean", stdout=out, stderr=err,
                                    timeout=BUILD_TIMEOUT_SECONDS, check=False).returncode
    except subprocess.TimeoutExpired as error:
        raise AdmissionError(f"probe build exceeded {BUILD_TIMEOUT_SECONDS}s") from error
    elapsed = time.monotonic() - started
    _require(status == 0, f"probe build failed with exit status {status}; see {stderr}")
    return {"id": "zip244-admission-build", "argv": command, "cwd": str(root / "lean"),
            "timeoutSeconds": BUILD_TIMEOUT_SECONDS, "elapsedSeconds": round(elapsed, 3),
            "exitCode": status, "executions": 1, "scope": SCOPE, "observationLevel": "component"}


def _await_response(process: subprocess.Popen[bytes], deadline: float, label: str) -> Json:
    _require(process.stdout is not None, f"{label}: stdout is unavailable")
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise AdmissionError(f"{label}: response exceeded {STREAM_TIMEOUT_SECONDS}s")
        ready, _, _ = select.select([process.stdout], [], [], remaining)
        if ready:
            raw = process.stdout.readline()
            if not raw:
                raise AdmissionError(f"{label}: probe closed stdout before a response")
            try:
                value = json.loads(raw)
            except json.JSONDecodeError as error:
                raise AdmissionError(f"{label}: non-JSON probe response") from error
            _require(isinstance(value, dict), f"{label}: response is not an object")
            return value
        if process.poll() is not None:
            raise AdmissionError(f"{label}: probe exited with {process.returncode} before a response")


def _send(process: subprocess.Popen[bytes], body: bytes, label: str) -> None:
    _require(process.stdin is not None, f"{label}: stdin is unavailable")
    try:
        process.stdin.write(body)
        process.stdin.flush()
    except BrokenPipeError as error:
        raise AdmissionError(f"{label}: probe closed stdin") from error


def _refusal(value: Json, kind: str, code: str, label: str) -> None:
    _require(value.get("status") == "refused" and value.get("kind") == kind and value.get("code") == code,
             f"{label}: expected {kind}/{code}, got {value}")


def _request(identifier: str, job: int, source: bytes) -> Json:
    return {"id": identifier, "job": job, "occurrence": 0, "request": None,
            "sourceHex": source.hex(), "start": 0, "limit": len(source),
            "operation": "txid", "signing": None}


def _recording_wrapper(output: Path, backend: Path) -> Path:
    wrapper = output / "recording-backend.sh"
    record = output / "primitive-batches.jsonl"
    command = [sys.executable, str(Path(__file__).resolve()), "--recording-backend", str(backend), str(record)]
    wrapper.write_text("#!/bin/sh\nexec " + " ".join(shlex.quote(part) for part in command) + "\n", encoding="utf-8")
    wrapper.chmod(0o700)
    return wrapper


def _primitive_jobs(record: Path) -> set[int]:
    if not record.exists():
        return set()
    jobs: set[int] = set()
    with record.open(encoding="utf-8") as source:
        for number, line in enumerate(source, 1):
            try:
                batch = json.loads(line)
            except json.JSONDecodeError as error:
                raise AdmissionError(f"primitive batch {number} is malformed") from error
            _require(isinstance(batch, list), f"primitive batch {number} is not an array")
            for request in batch:
                _require(isinstance(request, dict) and type(request.get("job")) is int,
                         f"primitive batch {number} has no integer job")
                jobs.add(request["job"])
    return jobs


def _run_stream(root: Path, output: Path, backend: Path) -> tuple[list[Json], Json]:
    worker = root / "lean/.lake/build/bin" / TARGET
    _require(worker.is_file() and os.access(worker, os.X_OK), f"compiled probe is unavailable: {worker}")
    wrapper = _recording_wrapper(output, backend)
    request_log = output / "requests.jsonl"
    oversize = output / "oversized-frame.bin"
    response_log = output / "responses.jsonl"

    positive = _request("zip244-admission-live", 91_001, VALID_V5_SOURCE)
    trailing_positive = deepcopy(positive)
    trailing_positive.update({"id": "zip244-admission-after-malformed", "job": 91_002})

    source_limit = _request("zip244-admission-source", 91_101,
                            b"\x00" * (CONTROL_SOURCE_HEX_BYTES // 2 + 1))
    script_limit = deepcopy(positive)
    script_limit.update({"id": "zip244-admission-script", "job": 91_102, "operation": "signature",
                         "request": 1, "signing": {"target": "shielded", "inputIndex": None,
                         "hashType": None, "previousOutputs": [{"value": 0,
                         "scriptPubKey": "00" * (CONTROL_SCRIPT_BYTES + 1)}]}})
    script_total_limit = deepcopy(positive)
    script_total_limit.update({"id": "zip244-admission-script-total", "job": 91_103, "operation": "signature",
                               "request": 1, "signing": {"target": "shielded", "inputIndex": None,
                               "hashType": None, "previousOutputs": [{"value": 0,
                               "scriptPubKey": "00" * (CONTROL_CONTEXT_SCRIPT_BYTES // 3 + 1)}] * 3}})
    context_limit = deepcopy(positive)
    context_limit.update({"id": "zip244-admission-context", "job": 91_104, "operation": "signature",
                          "request": 1, "signing": {"target": "shielded", "inputIndex": None,
                          "hashType": None, "previousOutputs": [{"value": 0, "scriptPubKey": ""}]
                          * (CONTROL_PREVIOUS_OUTPUTS + 1)}})
    malformed = b'{"id":\r\n'
    oversized_frame = b"{" + (b" " * CONTROL_REQUEST_LINE_BYTES)
    oversize.write_bytes(oversized_frame)

    with request_log.open("x", encoding="utf-8") as requests:
        for request in (positive, source_limit, script_limit, script_total_limit, context_limit):
            requests.write(_json_bytes(request).decode("utf-8"))
        requests.write(malformed.decode("utf-8"))
        requests.write(_json_bytes(trailing_positive, terminator=b"\r\n").decode("utf-8"))

    started = time.monotonic()
    process = subprocess.Popen([str(worker), str(wrapper), "--admission-test-limits"], cwd=root,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
    responses: list[Json] = []
    try:
        _send(process, _json_bytes(positive), "live request")
        responses.append(_await_response(process, time.monotonic() + STREAM_TIMEOUT_SECONDS, "live request"))
        _require(responses[-1].get("status") == "ok" and responses[-1].get("request") == positive,
                 "live request did not produce its complete response before stdin closed")

        _send(process, oversized_frame, "oversized unterminated request")
        responses.append(_await_response(process, time.monotonic() + STREAM_TIMEOUT_SECONDS,
                                         "oversized unterminated request"))
        _refusal(responses[-1], "resource", "request-line-length", "oversized unterminated request")

        # The LF belongs to the rejected oversized frame.  It must be drained rather
        # than parsed as a prefix of the following source request.
        _send(process, b"\n" + _json_bytes(source_limit, terminator=b"\r\n"), "source-limit request")
        _send(process, _json_bytes(script_limit), "script-limit request")
        _send(process, _json_bytes(script_total_limit), "script-total-limit request")
        _send(process, _json_bytes(context_limit), "context-limit request")
        _send(process, malformed + _json_bytes(trailing_positive, terminator=b"\r\n"), "recovery requests")
        for label in ("source-limit request", "script-limit request", "script-total-limit request",
                      "context-limit request", "malformed request", "post-malformed request"):
            responses.append(_await_response(process, time.monotonic() + STREAM_TIMEOUT_SECONDS, label))

        _refusal(responses[2], "resource", "source-length", "source-limit request")
        _refusal(responses[3], "resource", "script-length", "script-limit request")
        _refusal(responses[4], "resource", "script-total-length", "script-total-limit request")
        _refusal(responses[5], "resource", "previous-output-count", "context-limit request")
        _refusal(responses[6], "protocol", "malformed-request", "malformed request")
        _require(responses[7].get("status") == "ok" and responses[7].get("request") == trailing_positive,
                 "valid request after malformed input was not served")
        _require(process.stdin is not None, "probe stdin disappeared")
        process.stdin.close()
        try:
            status = process.wait(timeout=STREAM_TIMEOUT_SECONDS)
        except subprocess.TimeoutExpired as error:
            process.kill()
            raise AdmissionError(f"probe did not exit within {STREAM_TIMEOUT_SECONDS}s after EOF") from error
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
    elapsed = time.monotonic() - started
    stderr = process.stderr.read().decode("utf-8", "replace") if process.stderr is not None else ""
    (output / "probe.stderr.log").write_text(stderr, encoding="utf-8")
    _require(status == 0, f"probe exited with {status}; see {output / 'probe.stderr.log'}")

    with response_log.open("x", encoding="utf-8") as capture:
        for response in responses:
            capture.write(json.dumps(response, separators=(",", ":"), allow_nan=False) + "\n")

    jobs = _primitive_jobs(output / "primitive-batches.jsonl")
    _require(jobs == {positive["job"], trailing_positive["job"]},
             f"primitive exchange crossed an admission boundary: observed jobs {sorted(jobs)}")
    command = {"id": "zip244-admission-stream",
               "argv": [str(worker), str(wrapper), "--admission-test-limits"], "cwd": str(root),
               "timeoutSeconds": STREAM_TIMEOUT_SECONDS, "elapsedSeconds": round(elapsed, 3), "exitCode": status,
               "executions": len(CASE_IDS) - 1, "scope": SCOPE, "observationLevel": "component"}
    return responses, command


def run(root: Path, output: Path, blake_backend: Path, *, lake: str | None = None) -> tuple[dict[str, int], list[Json], list[Json]]:
    """Build and run the admission controls into a fresh evidence directory."""
    root = root.resolve(strict=True)
    backend = blake_backend.resolve(strict=True)
    _require(backend.is_file() and os.access(backend, os.X_OK), f"backend is not executable: {backend}")
    _require(not output.exists(), f"admission output must be fresh: {output}")
    output.mkdir(parents=True)
    commands = [_build(root, output, lake or os.environ.get("ZPOON_LAKE", "lake"))]
    responses, stream_command = _run_stream(root, output, backend)
    commands.append(stream_command)
    report = {"schemaVersion": 1, "gate": GATE, "scope": SCOPE, "caseCount": len(CASE_IDS),
              "caseIds": list(CASE_IDS), "budgets": {"requestLineBytes": REQUEST_LINE_BYTES,
              "sourceHexBytes": SOURCE_HEX_BYTES, "previousOutputCount": PREVIOUS_OUTPUTS,
              "scriptBytes": SCRIPT_BYTES, "contextScriptBytes": CONTEXT_SCRIPT_BYTES},
              "controlBudgets": {"requestLineBytes": CONTROL_REQUEST_LINE_BYTES,
              "sourceHexBytes": CONTROL_SOURCE_HEX_BYTES, "previousOutputCount": CONTROL_PREVIOUS_OUTPUTS,
              "scriptBytes": CONTROL_SCRIPT_BYTES, "contextScriptBytes": CONTROL_CONTEXT_SCRIPT_BYTES},
              "recovery": {"oversized": "refuse immediately then drain through LF before continuing",
              "malformed": "refuse the complete LF-delimited frame and continue"},
              "capture": {"requests": "requests.jsonl", "oversizedFrame": "oversized-frame.bin",
              "responses": "responses.jsonl", "primitiveBatches": "primitive-batches.jsonl"},
              "commands": commands, "responses": len(responses),
              "primitiveJobs": sorted(_primitive_jobs(output / "primitive-batches.jsonl"))}
    report_path = output / "report.json"
    _write_json(report_path, report)
    artifacts = [identity(path) for path in (output / "build.stdout.log", output / "build.stderr.log",
                 output / "requests.jsonl", output / "oversized-frame.bin", output / "responses.jsonl",
                 output / "primitive-batches.jsonl", output / "probe.stderr.log", report_path)]
    return {"zip244-admission": len(CASE_IDS)}, commands, artifacts


def _recording_backend(arguments: list[str]) -> int:
    if len(arguments) != 2:
        raise SystemExit("usage: zip244_admission_controls.py --recording-backend BACKEND RECORD")
    backend, record = (Path(arguments[0]).resolve(strict=True), Path(arguments[1]).resolve())
    payload = sys.stdin.buffer.read()
    try:
        request = json.loads(payload)
    except json.JSONDecodeError as error:
        raise SystemExit("recording wrapper received malformed primitive JSON") from error
    with record.open("a", encoding="utf-8") as out:
        out.write(json.dumps(request, separators=(",", ":"), allow_nan=False) + "\n")
    try:
        completed = subprocess.run([str(backend)], input=payload, stdout=sys.stdout.buffer, stderr=sys.stderr.buffer,
                                   timeout=BACKEND_TIMEOUT_SECONDS, check=False)
    except subprocess.TimeoutExpired:
        return 124
    return completed.returncode


def main(arguments: list[str] | None = None) -> int:
    arguments = sys.argv[1:] if arguments is None else arguments
    if arguments[:1] == ["--recording-backend"]:
        return _recording_backend(arguments[1:])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True,
                        help="fresh directory for request/response and primitive-batch evidence")
    parser.add_argument("--blake-backend", type=Path, required=True,
                        help="pinned blake2b256-batch executable delegated by the recording wrapper")
    parser.add_argument("--lake", default=os.environ.get("ZPOON_LAKE", "lake"))
    options = parser.parse_args(arguments)
    counts, _, _ = run(options.root, options.output, options.blake_backend, lake=options.lake)
    print(f"{GATE}: {counts['zip244-admission']} executed controls", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
