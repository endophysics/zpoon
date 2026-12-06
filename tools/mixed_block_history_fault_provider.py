#!/usr/bin/env python3
"""One-shot History.Backend fault provider for mixed-block replay witnesses."""

from __future__ import annotations

import json
import os
import sys
from hashlib import blake2b
from pathlib import Path
from typing import Any


def _line(value: Any) -> bytes:
    return json.dumps(value, separators=(",", ":"), sort_keys=True).encode("utf-8") + b"\n"


def _record(ledger: Path, value: dict[str, Any]) -> None:
    ledger.parent.mkdir(parents=True, exist_ok=True)
    with ledger.open("ab") as stream:
        stream.write(_line(value))
        stream.flush()
        os.fsync(stream.fileno())


def _reply(request: dict[str, Any]) -> list[dict[str, Any]]:
    try:
        digest = blake2b(
            bytes.fromhex(request["input"]), digest_size=32,
            person=bytes.fromhex(request["personalization"]),
        ).hexdigest()
    except (KeyError, TypeError, ValueError) as error:
        raise ValueError(f"malformed Blake request: {error}") from error
    return [{**request, "digest": digest}]


def _ledger(default: str) -> Path:
    override = os.environ.get("ZPOON_MIXED_HISTORY_LEDGER")
    return Path(override if override else default).resolve()


def _write(stream: Any, value: Any) -> None:
    stream.write(_line(value))
    stream.flush()


def _atomic_fault_write(payload: bytes) -> None:
    descriptor = sys.stdout.fileno()
    pipe_buf = os.fpathconf(descriptor, "PC_PIPE_BUF")
    if len(payload) > pipe_buf:
        raise ValueError(f"fault payload {len(payload)} exceeds PIPE_BUF {pipe_buf}")
    if os.write(descriptor, payload) != len(payload):
        raise ValueError("could not enqueue the invalid frame and its honest successor atomically")

def _serve(backend: str, fault: str, target_job: int, default_ledger: str) -> int:
    ledger = _ledger(default_ledger)
    # A fresh ledger marks a new witness run; the first matching request faults.
    consumed = ledger.exists()
    _record(
        ledger,
        {
            "event": "start",
            "backend": str(Path(backend).resolve()),
            "fault": fault,
            "targetJob": target_job,
            "honestRows": "hashlib.blake2b",
            "atomicDelivery": ("darwin-single-writer-pipe" if sys.platform == "darwin" else "posix-pipe-pipe-buf"),
            "pid": os.getpid(),
        },
    )
    for raw in sys.stdin.buffer:
        try:
            request, = json.loads(raw)
            if not isinstance(request, dict):
                raise ValueError("request is not an object")
            honest = _reply(request)
        except Exception as error:
            _record(ledger, {"event": "input-error", "error": str(error)})
            return 2

        applies = (
            not consumed
            and request.get("job") == target_job
            and ((fault == "foreign" and request.get("occurrence") == 0)
                 or (fault in {"malformed", "eof"} and request.get("occurrence") == 1))
        )
        if not applies:
            _record(ledger, {"event": "reply", "request": request, "reply": honest})
            _write(sys.stdout.buffer, honest)
            continue

        consumed = True
        if fault == "foreign":
            foreign = [{**honest[0], "job": target_job + 1}]
            _record(
                ledger,
                {
                    "event": "fault",
                    "fault": fault,
                    "request": request,
                    "invalid": foreign,
                    "queued": honest,
                },
            )
            _atomic_fault_write(_line(foreign) + _line(honest))
        elif fault == "malformed":
            _record(
                ledger,
                {
                    "event": "fault",
                    "fault": fault,
                    "request": request,
                    "invalid": "not-json",
                    "queued": honest,
                },
            )
            _atomic_fault_write(b"not-json\n" + _line(honest))
        else:
            _record(
                ledger,
                {
                    "event": "fault",
                    "fault": fault,
                    "request": request,
                    "invalid": None,
                    "queued": None,
                },
            )
            # Keep the child alive with its output closed. A no-retirement
            # mutant must confront this same dead stream, not a local reset.
            os.close(sys.stdout.fileno())
            sys.stdin.buffer.read()
            return 0
    return 0


def main(argv: list[str]) -> int:
    if len(argv) < 5:
        raise SystemExit(
            "usage: mixed_block_history_fault_provider.py BACKEND FAULT JOB LEDGER [--history-lines]"
        )
    backend, fault, job, ledger, *mode = argv[1:]
    if fault not in {"foreign", "malformed", "eof"}:
        raise SystemExit(f"unsupported fault: {fault}")
    if mode != ["--history-lines"]:
        os.execv(backend, [backend, *mode])
    return _serve(backend, fault, int(job), ledger)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
