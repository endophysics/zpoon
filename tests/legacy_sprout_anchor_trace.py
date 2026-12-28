#!/usr/bin/env python3
"""Exercise the C++ kind-8 trace independently of proof acceptance."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from sprout_cases import _v2_joinsplits, parse_block
from sprout_tree_reference import Frontier, ZERO, construct, original


def require(condition, label):
    if not condition:
        raise ValueError(label)


def main(args):
    seed = (ROOT / "fixtures/historical/sprout/blocks/0000000101.raw").read_bytes()
    require(hashlib.sha256(seed).hexdigest() == "1273d3b2b06f6864c4bfc91c37cd385a9c3ae27e1ebc5e9e52cea5fa970727df",
            "unexpected original fixture")
    parsed = parse_block(seed)
    coinbase = parsed["transactions"][0]
    template = bytes.fromhex(parsed["transactions"][1]["rawSprout"]["joinSplits"][0]["wireHex"])
    prefix = seed[:parsed["headerStop"]]
    initial = seed[coinbase["start"]:coinbase["stop"]]

    def block(*transactions):
        def tx(rows):
            splits = [template[:16] + root + template[48:112] + b"".join(pair) + template[176:] for root, pair in rows]
            return _v2_joinsplits(2, 0, splits, bytes(96))
        return prefix + bytes([len(transactions) + 1]) + initial + b"".join(map(tx, transactions))

    pair = lambda i: (bytes([i]) * 32, bytes([i + 1]) * 32)
    parent = Frontier()
    s0 = parent.append(pair(1))
    branched = [(parent.root, pair(1)), (parent.root, pair(3)), (s0.root, pair(5))]
    aliases = [(parent.root, (ZERO, ZERO)), (parent.root, (ZERO, ZERO)), (parent.root, pair(7))]
    known = parent.observe()
    entries = [{"root": known["root"], "frontier": known["frontier"]}]
    profile = hashlib.sha256(args.profile.read_bytes()).hexdigest()
    frames = [{"command": "hello"}]
    checks = []

    def trace(name, raw, expected, *, inventory=entries, ctx=None):
        source = original(raw)
        job = dict(kind=8, height=101, txIndex=0, joinSplitIndex=0, previousOutputs=[],
                   blockHash=source["blockHash"], parentHash=source["parentHash"], history=None,
                   profileSha256=profile, rawSha256=source["rawSha256"], saplingFrontier="",
                   sproutFrontier=known["frontier"], sproutAnchorTrees=inventory)
        job.update(ctx or {})
        frames.extend(({"command": "project", "rawBlock": raw.hex()}, {"command": "execute", "jobs": [job]}))
        if expected is True:
            computed = construct(source, known, [known])["trace"]
            expected = {"ok": True, "code": "ok", "anchorTrace": [
                {field: value for field, value in row.items() if not field.endswith("LeafCount")} for row in computed]}
        checks.append((name, job, expected))

    trace("nonadjacent-interstitial", block(branched), True)
    trace("no-intermediate-leakage", block(branched, [(s0.root, pair(9))]),
          {"ok": False, "code": "sprout_anchor", "anchorTrace": []})
    trace("equal-roots-use-first-interstitial-over-parent", block(aliases), True)
    expected_alias = checks[-1][2]["anchorTrace"]
    require(expected_alias[0]["inputFrontier"] != expected_alias[1]["inputFrontier"] == expected_alias[2]["inputFrontier"],
            "case does not distinguish an identical root with different frontiers")
    trace("same-root-duplicate-parent-cache", block(branched), "invalid or duplicate Sprout anchor tree",
          inventory=entries + entries)
    trace("false-parent-cache-association", block(branched), "invalid or duplicate Sprout anchor tree",
          inventory=[{**entries[0], "frontier": s0.encode().hex()}])
    trace("noncanonical-cache", block(branched), "trailing Sprout frontier",
          inventory=[{**entries[0], "frontier": known["frontier"] + "00"}])
    trace("foreign-job-identity", block(branched), "job does not bind profile/raw block",
          ctx={"parentHash": "00" * 32})
    trace("healthy-trace-after-refusals", block(branched), True)
    frames.append({"command": "close"})
    payload = "".join(json.dumps({"schemaVersion": 2, **frame}) + "\n" for frame in frames).encode()
    argv = [str(args.worker), "primitives", "--profile", str(args.profile), "--params", str(args.params)]
    result = subprocess.run(argv, input=payload, capture_output=True, timeout=10)
    args.output.mkdir(parents=True, exist_ok=True)
    for name, raw in [("stdin.jsonl", payload), ("stdout.jsonl", result.stdout), ("stderr", result.stderr),
                      ("expected.json", json.dumps(checks, indent=2).encode()), ("argv.json", json.dumps(argv).encode()),
                      ("exit", f"{result.returncode}\n".encode())]:
        (args.output / name).write_bytes(raw)
    require(result.returncode == 0, "native process failed")
    replies = list(map(json.loads, result.stdout.splitlines()))
    require(len(replies) == len(frames) and replies[-1]["outcome"] == "closed", "incomplete response sequence")
    require(replies[0]["profileSha256"] == profile and replies[0]["capabilities"]["sproutAnchorTrace"], "wrong hello")
    for (name, job, expected), (project, execute) in zip(checks, zip(replies[1::2], replies[2::2]), strict=True):
        require(project["outcome"] == "ok" and project["block"]["rawSha256"] == job["rawSha256"], f"{name}: project")
        if isinstance(expected, str):
            require(execute["outcome"] == "operational" and execute["code"] == expected, f"{name}: {execute}")
        else:
            require(execute["outcome"] == "ok" and len(execute["receipts"]) == 1, f"{name}: execute")
            receipt = execute["receipts"][0]
            require(receipt["job"] == job and all(receipt[key] == value for key, value in expected.items()), name)
    print("legacy Sprout anchor trace: 8 exact structural cases; no proof or authorization claims")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker", "profile", "params", "output"):
        parser.add_argument(name, type=Path)
    main(parser.parse_args())
