#!/usr/bin/env python3
"""Exercise the pinned Zebra Mainnet Canopy adapter, not a Lean history replay."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from capture_mainnet_prefix import describe, encoded, file_sha256, read_block, require, write_atomic

COMPONENTS = {"headers", "utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors",
              "saplingNullifiers", "historyPeaks", "prefix"}
FRAME_LIMIT = 64 * 1024 * 1024  # The replay runner's bounded historical response size.
ADAPTER_EXIT_TIMEOUT_SECONDS = 1_800  # Separate from the whole-stage supervisor deadline.


def checkpoint_prefix(path: Path, parent: int) -> list[tuple[int, str]]:
    result = []
    with path.open(encoding="ascii") as source:
        for line in source:
            height_text, block_hash = line.split()
            height = int(height_text)
            require(height > (result[-1][0] if result else -1) and len(bytes.fromhex(block_hash)) == 32,
                    "invalid official checkpoint ordering or hash")
            result.append((height, block_hash))
            if height >= parent:
                break
    require(bool(result) and result[0][0] == 0 and result[-1][0] >= parent,
            "pinned Mainnet checkpoints do not cover the required parent")
    return result


def verify_prefix(corpus: Path, genesis: bytes, checkpoints: list[tuple[int, str]], parent: int, event) -> dict:
    target, _ = checkpoints[-1]
    required = dict(checkpoints)
    first_canopy = {}
    parent_row = {}
    total_bytes = 0
    index_digest = hashlib.sha256()
    with (corpus / "prefix.index.jsonl").open("rb") as stream:
        tip = "0" * 64
        for height in range(target + 1):
            line = stream.readline(4097)
            require(0 < len(line) <= 4096 and line.endswith(b"\n"), f"missing complete original corpus row at {height}")
            row = json.loads(line)
            require(row.get("path") == f"blocks/{height:010d}.raw", f"unexpected corpus path at {height}")
            raw = read_block(corpus / row["path"])
            require(row == describe(raw, height, tip, genesis), f"raw identity/index mismatch at {height}")
            tip = row["blockHash"]
            if height in required:
                require(tip == required[height], f"original corpus differs from the official checkpoint at {height}")
            index_digest.update(line)
            total_bytes += len(raw)
            if height == parent:
                parent_row = row
            if height == parent + 1:
                first_canopy = row
            if height % 10_000 == 0 or height == target:
                event("io_progress", stage="verify-corpus", height=height)
    require(bool(first_canopy), "the official checkpoint does not contain the first Canopy block")
    return {"indexThroughOfficialEndSha256": index_digest.hexdigest(), "verifiedBlocks": target + 1,
            "originalBytes": total_bytes, "parent": parent_row, "firstCanopy": first_canopy}


def verify_ranges(path: Path, checkpoints: list[tuple[int, str]]) -> None:
    start = 0
    with path.open(encoding="utf-8") as stream:
        for end, block_hash in checkpoints:
            row = json.loads(stream.readline(4097))
            require(row.get("startHeight") == start and row.get("endHeight") == end
                    and row.get("officialCheckpointHash") == block_hash
                    and row.get("observedSuccessfulFutures") == end - start + 1,
                    f"adapter did not report the exact official range {start}..{end}")
            start = end + 1
        require(not stream.read(1), "adapter reported extra official ranges")


def receive(process: subprocess.Popen) -> tuple[dict, bytes]:
    line = process.stdout.readline(FRAME_LIMIT + 1)
    require(0 < len(line) <= FRAME_LIMIT and line.endswith(b"\n"), "adapter ended or emitted an incomplete/oversize frame")
    row = json.loads(line)
    require(isinstance(row, dict) and row.get("schemaVersion") == 2, "adapter returned an invalid response schema")
    return row, line


def send(process: subprocess.Popen, command: str, **fields) -> None:
    process.stdin.write(encoded({"schemaVersion": 2, "command": command, **fields}))
    process.stdin.flush()


def expect_response(row: dict, **fields) -> None:
    if any(row.get(key) != value for key, value in fields.items()):
        raise ValueError(f"unexpected adapter response for {fields}: {json.dumps(row)[:4096]}")


def snapshot(process: subprocess.Popen, profile_hash: str, parent: dict) -> dict:
    send(process, "snapshot")
    row, line = receive(process)
    expect_response(row, outcome="snapshot_begin")
    state = row["state"]
    expect_response(state, profileSha256=profile_hash, height=parent["height"], tip=parent["blockHash"])
    wire_digest = hashlib.sha256(line)
    wire_bytes = len(line)
    ordinals: Counter[str] = Counter()
    counts = dict.fromkeys(COMPONENTS, 0)
    while True:
        row, line = receive(process)
        wire_digest.update(line)
        wire_bytes += len(line)
        if row.get("outcome") == "snapshot_end":
            expect_response(row, counts=counts)
            require(counts["prefix"] == parent["height"] + 1, "parent snapshot omitted original prefix entries")
            return {"state": state, "counts": counts, "pages": sum(ordinals.values()),
                    "wireBytes": wire_bytes, "wireSha256": wire_digest.hexdigest(), "rawFramesRetained": False}
        expect_response(row, outcome="snapshot_page")
        component, entries = row.get("component"), row.get("entries")
        require(component in COMPONENTS and type(row.get("ordinal")) is int and row["ordinal"] == ordinals[component]
                and isinstance(entries, list) and 0 < len(entries) <= 256, "unexpected snapshot component/page sequence")
        ordinals[component] += 1
        counts[component] += len(entries)


def close_adapter(process: subprocess.Popen, event, height: int, *, timeout: float = ADAPTER_EXIT_TIMEOUT_SECONDS) -> dict:
    started = time.monotonic()
    event("stage_start", stage="adapter-close", height=height, exitTimeoutSeconds=timeout)
    send(process, "close")
    acknowledged, _ = receive(process)
    expect_response(acknowledged, outcome="closed", stage="close", reasonCode="ok")
    process.stdin.close()
    event("adapter_close_acknowledged", stage="adapter-close", height=height, response=acknowledged)
    try:
        status = process.wait(timeout=timeout)
    except subprocess.TimeoutExpired as error:
        raise ValueError(f"adapter acknowledged close but did not exit within {timeout:g}s") from error
    require(status == 0, f"adapter exited with status {status} after acknowledging close")
    # A post-ack reply or a descriptor left open by a descendant is not clean
    # shutdown. Do not block here; the outer supervisor still owns the job.
    os.set_blocking(process.stdout.fileno(), False)
    require(process.stdout.read(1) == b"", "adapter did not leave stdout at EOF after close")
    result = {"elapsedSeconds": round(time.monotonic() - started, 3), "exitTimeoutSeconds": timeout,
              "response": acknowledged, "exitCode": status, "stdoutClosed": True}
    event("stage_complete", stage="adapter-close", height=height, **result)
    return result


def run(args, event) -> dict:
    profile = json.loads(args.profile.read_bytes())
    profile_hash = file_sha256(args.profile)
    canopy = profile["consensus"]["activations"]["canopy"]
    require(profile["network"]["kind"] == "mainnet" and profile["profileId"] == "zcash-historical-mainnet-v2"
            and canopy == 1_046_400 and profile["consensus"]["pow"]["equihashN"] == 200
            and profile["consensus"]["pow"]["equihashK"] == 9, "expected the pinned Mainnet production profile")
    parent = canopy - 1
    checkpoints = checkpoint_prefix(args.checkpoints, parent)
    target, target_hash = checkpoints[-1]
    zebra = next(source for source in profile["sources"] if source["role"] == "canopy")
    inputs = args.output / "inputs"
    state = args.output / "oracle-state"
    inputs.mkdir()
    state.mkdir()

    def begin(stage, height):
        event("stage_start", stage=stage, height=height)
        return time.monotonic()

    def finish(stage, height, start, **details):
        row = {"elapsedSeconds": round(time.monotonic() - start, 3), **details}
        event("stage_complete", stage=stage, height=height, **row)
        return row

    start = begin("verify-corpus", 0)
    verification = verify_prefix(args.corpus, bytes.fromhex(profile["consensus"]["genesis"]["rawHex"]),
                                 checkpoints, parent, event)
    require(verification["parent"]["blockHash"] == args.parent_hash
            and verification["firstCanopy"]["blockHash"] == args.canopy_hash,
            "verified parent/Canopy block do not match the separately recorded Mainnet hashes")
    verification.update(finish("verify-corpus", target, start))

    evidence_dir = inputs / "official-checkpoints"
    command = [str(args.adapter), "--profile", str(args.profile), "--prefix-index", str(args.corpus / "prefix.index.jsonl"),
               "--corpus-root", str(args.corpus), "--lookahead-root", str(args.corpus), "--state-dir", str(state / "canopy"),
               "--parent-height", str(parent), "--evidence-dir", str(evidence_dir)]
    adapter_hash = file_sha256(args.adapter)
    started = begin("bootstrap", parent)
    write_atomic(args.output / "adapter-invocation.json", encoded({"command": command, "sha256": adapter_hash}))
    process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        send(process, "hello")
        hello, _ = receive(process)
        expect_response(hello, outcome="ok", stage="initialize", sourcePin=zebra["revision"],
                        profileSha256=profile_hash, parent={"height": parent, "hash": args.parent_hash})
        require(hello.get("capabilities", {}).get("equihash200_9") is True, "adapter did not attest the pinned PoW capability")
        admission = hello["checkpointAdmission"]
        expect_response(admission, mode="original-mainnet-official-sparse-checkpoint-ranges", historicalParentHeight=parent,
                        officialEndHeight=target, officialEndHash=target_hash, lookaheadBlocks=target - parent,
                        observedRanges=len(checkpoints), materializedPrefixBlocks=parent + 1, preCanopyFullValidation=False,
                        originalIndexThroughOfficialEndSha256=verification["indexThroughOfficialEndSha256"])
        ranges = evidence_dir / "observed-official-ranges.jsonl"
        verify_ranges(ranges, checkpoints)
        bootstrap = finish("bootstrap", parent, started, officialRangeJournalSha256=file_sha256(ranges), **admission)

        started = begin("parent-snapshot", parent)
        parent_snapshot = snapshot(process, profile_hash, verification["parent"])
        parent_snapshot.update(finish("parent-snapshot", parent, started, wireBytes=parent_snapshot["wireBytes"]))
        write_atomic(args.output / "parent-snapshot-receipt.json", encoded(parent_snapshot))

        started = begin("first-canopy-block", canopy)
        row = verification["firstCanopy"]
        raw = read_block(args.corpus / row["path"])
        require(hashlib.sha256(raw).hexdigest() == row["rawSha256"], "first Canopy raw changed after verification")
        send(process, "validate", rawBlock=raw.hex(), commit=True)
        committed, _ = receive(process)
        write_atomic(args.output / "first-canopy-observation.json", encoded({"original": row, "response": committed}))
        expect_response(committed, outcome="accepted", stage="commit", height=canopy, blockHash=args.canopy_hash)
        first = finish("first-canopy-block", canopy, started, response=committed)
        shutdown = close_adapter(process, event, canopy)
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=3)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=3)
        process.stdin.close()
        process.stdout.close()
    return {"schemaVersion": 1, "status": "passed", "scope": "adapter-only Mainnet official checkpoint admission, "
            "parent materialization and real first Canopy semantic commit; not historical Lean or pre-Canopy full validation",
            "profileSha256": profile_hash, "adapterSha256": adapter_hash, "zebra": zebra,
            "checkpointListSha256": file_sha256(args.checkpoints), "corpus": str(args.corpus), "verifyCorpus": verification,
            "bootstrap": bootstrap, "parentSnapshot": parent_snapshot, "firstCanopy": first, "adapterShutdown": shutdown}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("adapter", "profile", "checkpoints", "corpus", "output"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--parent-hash", required=True)
    parser.add_argument("--canopy-hash", required=True)
    args = parser.parse_args()
    args.output.mkdir()
    with (args.output / "events.jsonl").open("xb") as journal:
        def event(kind, **row):
            journal.write(encoded({"kind": kind, "unixSeconds": time.time(), **row}))
            journal.flush()

        try:
            report = run(args, event)
        except (KeyError, OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
            event("preflight_failure", error=str(error))
            print(f"Mainnet Canopy adapter preflight failed: {error}", file=sys.stderr)
            return 1
        write_atomic(args.output / "canopy-preflight.json", encoded(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
