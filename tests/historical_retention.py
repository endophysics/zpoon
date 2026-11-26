#!/usr/bin/env python3
"""Compare real configured-era replays and inject one wrong handoff snapshot entry."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
PROFILES = {
    "fast": "zcash-historical-eras-regtest-v3.json",
    "canopy": "zcash-historical-canopy-pow-regtest-v4.json",
    "nu6": "configured-regtest-nu6.json",
    "nu63": "configured-regtest-nu63.json",
}


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def rows(path):
    with path.open("rb") as source:
        return [json.loads(line) for line in source]


def without_controls(source, target, profile):
    target.mkdir()
    prefix = rows(source / "prefix.index.jsonl")
    for row in prefix:
        relative = Path(row["path"])
        original = source / relative
        output = target / relative
        require(original.is_relative_to(source) and original.resolve() == original and sha(original) == row["rawSha256"],
                "fixture raw bytes differ from the original indexed corpus")
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, output)
    index = source / "prefix.index.jsonl"
    shutil.copyfile(index, target / index.name)
    manifest = read(source / "manifest.json")
    require(manifest["indexSha256"] == sha(index) and prefix[-1]["height"] == manifest["lastHeight"], "fixture index differs")
    selected = set(manifest["selectedSnapshots"])
    selected.update({0, manifest["lastHeight"]})
    for height in profile["consensus"]["activations"].values():
        if height is not None:
            selected.update(height + delta for delta in (-1, 0, 1) if 0 <= height + delta <= manifest["lastHeight"])
    manifest.update(controlsSha256=hashlib.sha256(b"").hexdigest(), selectedSnapshots=sorted(selected), coverage={})
    (target / "controls.index.jsonl").touch()
    (target / "manifest.json").write_text(json.dumps(manifest) + "\n")
    return manifest, prefix


def invoke(args, profile, corpus, output, *, compact=False, canopy_adapter=None):
    command = [str(args.runner), "history-replay", "--root", str(ROOT), "--profile", str(profile), "--corpus", str(corpus),
               "--adapter", str(args.inputs / "bin/historical-era-modern"),
               "--legacy-adapter", str(args.inputs / "bin/historical-era-legacy"),
               "--canopy-adapter", str(canopy_adapter or args.canopy_adapter),
               "--worker", str(args.worker), "--params", str(args.inputs / "parameters"),
               "--source-archives", str(args.source_archives), "--output", str(output), "--deadline-secs", "600", "--fuzz-seconds", "0"]
    if compact:
        command.append("--measure-io")
    log = output.with_suffix(".cli.log")
    started = time.monotonic()
    with log.open("xb") as console:
        result = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=console, stderr=subprocess.STDOUT, check=False)
    return {"command": command, "exitCode": result.returncode, "elapsedSeconds": round(time.monotonic() - started, 3),
            "log": str(log), "logSha256": sha(log)}


def check_pair(full, compact, manifest, prefix, canopy_parent, nu6, nu63):
    old, new = read(full / "qualification.json"), read(compact / "qualification.json")
    for report in (old, new):
        require(report["status"] == "completed_not_promoted" and report["validatedThrough"] == manifest["lastHeight"],
                "not every original block reached successful replay completion")
    require(new["retentionClassification"] == "compact_digest_only_not_raw_qualification"
            and new["protocolRetention"] == "digestOnly" and new["snapshotRetention"] == "comparisonReceiptsOnly",
            "compact result did not declare its actual evidence scope")
    full_events, compact_events = rows(full / "events.jsonl"), rows(compact / "events.jsonl")
    blocks = [event for event in full_events if event["kind"] == "block"]
    require(len(blocks) == manifest["lastHeight"], "full replay omitted original acceptance observations")
    post_nu6_observations = []
    for block, original in zip(blocks, prefix[1:], strict=True):
        require(block["blockHash"] == original["blockHash"] and block["height"] == original["height"]
                and block["candidate"]["outcome"] == "accepted" and block["references"]
                and all(reference["outcome"] == "accepted" for reference in block["references"]), "healthy original block did not agree")
        if nu6 is not None and block["height"] >= nu6:
            observation = block.get("acceptedLedgerObservation")
            require(observation and observation["nativeSuppliedMonetaryState"] is False
                    and observation["rawBoundProjection"]["rawSha256"] == original["rawSha256"],
                    "NU6 acceptance omitted raw-bound ledger observation")
            receipts = observation["primitiveReceipts"]
            require(all(index < len(receipts) and receipts[index]["job"]["kind"] == 1
                        for index in observation["ordinaryTransparentScriptReceiptIndexes"]),
                    "NU6 ledger observation mislabeled transparent input contexts")
            post_nu6_observations.append(observation)
    if nu6 is not None:
        require(any(observation["ordinaryTransparentScriptReceiptIndexes"] for observation in post_nu6_observations)
                and any(observation["signedTransactionIndexes"] for observation in post_nu6_observations),
                "NU6 fixture omitted joined ordinary-fee or shielded signed-activity observations")
    def comparisons(events):
        result = {}
        for event in events:
            if event["kind"] == "complete_state_equal":
                key = event["height"], event["label"]
                require(key not in result and event["comparisonOutcome"] == "identical", "missing or repeated entry-by-entry agreement")
                result[key] = event["snapshots"]
        return result

    expected = {(height, "accepted") for height in manifest["selectedSnapshots"]}
    if canopy_parent is not None:
        expected.add((canopy_parent, "handoff_parent"))
    if nu6 is not None:
        required = {(height, "accepted") for height in range(nu6 - 1, manifest["lastHeight"] + 1)}
        require(required <= expected, "NU6 configured replay did not compare every accepted NU6 boundary and tail height")
    full_comparisons, compact_comparisons = comparisons(full_events), comparisons(compact_events)
    require(full_comparisons == compact_comparisons and set(full_comparisons) == expected,
            "full and compact snapshot identities/components or compared heights differ")
    for (height, label), snapshots in compact_comparisons.items():
        for item in snapshots:
            path = full / "snapshots/primary" / f"{height:010d}-{label}" / item["source"]
            receipt = item["snapshot"]
            require(receipt["identity"]["tip"] == prefix[height]["blockHash"] and receipt["identity"]["height"] == height,
                    "snapshot observes a different chain endpoint")
            state = read(path / "state.json")
            if nu6 is not None and height >= nu6:
                deferred = receipt["identity"].get("deferredValueBalance")
                require(isinstance(deferred, int) and deferred >= 0
                        and state.get("deferredValueBalance") == deferred,
                        "NU6 full or compact snapshot omitted the compared deferred balance")
            if nu63 is not None and height >= nu63:
                require(all(state[field] == receipt["identity"][field]
                            for field in ("ironwoodRoot", "ironwoodLeafCount", "ironwoodValueBalance"))
                        and {"ironwoodAnchors", "ironwoodNullifiers"} <=
                            {entry["component"] for entry in receipt["componentSha256"]},
                        "NU6.3 parity omitted Ironwood coordinates or namespace digests")
            files = [("state.json", receipt["stateSha256"]), ("completion.json", receipt["completionSha256"])]
            files += [(f"{row['component']}.jsonl", row["sha256"]) for row in receipt["componentSha256"]]
            require(all(sha(path / file) == expected for file, expected in files)
                    and sum((path / file).stat().st_size for file, _ in files) == receipt["bytes"],
                    "compact snapshot disagrees with the independently hashed retained full snapshot")
    require(not any((compact / "snapshots").iterdir()) and not (compact / "frames").exists()
            and not list((compact / "logs").glob("*.raw")), "compact replay retained raw snapshots or transcript files")
    compact_processes = sorted((compact / "processes").glob("*.json"))
    require(compact_processes and [p.name for p in compact_processes] == sorted(p.name for p in (full / "processes").glob("*.json")),
            "compact replay did not exercise all applicable runtime participants")
    protocol_bytes = 0
    for descriptor in compact_processes:
        observed, original = read(descriptor), read(full / "processes" / descriptor.name)
        for stream in ("stdin", "stdout", "stderr"):
            actual, previous = observed[stream], original[stream]
            require(actual["path"] is None and len(actual["sha256"]) == 64, "compact omitted the digest-only stream receipt")
            if stream != "stderr":
                require((actual["bytes"], actual["sha256"]) == (previous["bytes"], previous["sha256"]),
                        f"full/compact exact validation protocol differs: {descriptor.name}/{stream}")
            protocol_bytes += actual["bytes"]
    if canopy_parent is not None:
        require(any(block["height"] == canopy_parent + 1 and block["canopyFullCommitPresent"] for block in blocks)
                and any(item["source"] == "canopy-reference" for item in compact_comparisons[canopy_parent, "handoff_parent"]),
                "paired runs did not execute the genuine full-PoW Canopy handoff")
    return {"originalBlocksIncludingGenesis": len(prefix), "endpoint": prefix[-1], "comparisonCount": len(expected),
            "comparisonHeights": list(manifest["selectedSnapshots"]), "additionalHandoffParent": canopy_parent,
            "protocolBytesObserved": protocol_bytes, "rawProtocolBytesRetainedCompact": 0,
            "byteIdenticalValidationProtocol": True, "snapshotComponentsIndependentlyCheckedAgainstFull": True}


def proxy(real, height, argv):
    """Forward the genuine Canopy adapter; corrupt the first page of ancestry at handoff."""
    with subprocess.Popen([real, *argv], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        for request in sys.stdin.buffer:
            process.stdin.write(request)
            process.stdin.flush()
            response = process.stdout.readline()
            require(response, "real adapter stopped in proxy")
            row = json.loads(response)
            sys.stdout.buffer.write(response)
            if row.get("outcome") == "snapshot_begin":
                mutate = row["state"]["height"] == height
                while True:
                    response = process.stdout.readline()
                    require(response, "real adapter stopped in snapshot proxy")
                    row = json.loads(response)
                    if mutate and row.get("component") == "prefix":
                        entry = row["entries"][0]
                        old = entry["rawSha256"]
                        entry["rawSha256"] = ("a" if old[0] != "a" else "b") + old[1:]
                        response = (json.dumps(row, separators=(",", ":")) + "\n").encode()
                        mutate = False
                    sys.stdout.buffer.write(response)
                    if row.get("outcome") != "snapshot_page":
                        break
            sys.stdout.buffer.flush()
        process.stdin.close()
    return process.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--worker", type=Path, required=True)
    parser.add_argument("--source-archives", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, required=True, help="qualified bin/, parameters/, and corpora/ parent")
    parser.add_argument("--output", type=Path, required=True, help="fresh evidence directory")
    parser.add_argument("--canopy-adapter", type=Path, required=True, help="actual Canopy reference binary")
    args = parser.parse_args()
    args.output.mkdir()
    pairs = {}
    mismatch_fixture = None
    for fixture, name in PROFILES.items():
        profile_path = ROOT / "profiles" / name
        profile = read(profile_path)
        parent = profile["consensus"]["activations"]["canopy"] - 1 if profile["network"]["zebraCompatible"] else None
        corpus, full, compact = [args.output / f"{fixture}-{variant}" for variant in ("original", "full", "compact")]
        manifest, prefix = without_controls(args.inputs / "corpora" / fixture, corpus, profile)
        a, b = invoke(args, profile_path, corpus, full), invoke(args, profile_path, corpus, compact, compact=True)
        require(a["exitCode"] == b["exitCode"] == 0, f"paired original fixture replay failed: {a['log']}, {b['log']}")
        activations = profile["consensus"]["activations"]
        nu6 = activations.get("nu6") if fixture in {"nu6", "nu63"} else None
        nu63 = activations.get("nu6_3") if fixture == "nu63" else None
        pairs[fixture] = {"full": a, "compact": b, **check_pair(full, compact, manifest, prefix, parent, nu6, nu63)}
        if fixture == "canopy":
            mismatch_fixture = profile_path, corpus, parent
    profile_path, corpus, parent = mismatch_fixture
    patch = args.output / "alter-snapshot-adapter"
    proxy_cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "proxy", str(args.canopy_adapter), str(parent)]
    patch.write_text('#!/bin/sh\nexec ' + shlex.join(proxy_cmd) + ' "$@"\n')
    patch.chmod(0o755)
    mismatch = args.output / "canopy-mismatch"
    invocation = invoke(args, profile_path, corpus, mismatch, compact=True, canopy_adapter=patch)
    require(invocation["exitCode"] != 0, "deliberately changed handoff state passed")
    event = [row for row in rows(mismatch / "events.jsonl") if row["kind"] == "compact_state_comparison_failed"]
    require(len(event) == 1 and event[0]["label"] == "handoff_parent" and event[0]["height"] == parent,
            "the deliberate mismatch did not reach the real handoff comparison")
    diagnostic = mismatch / "diagnostics" / f"primary-{parent:010d}-handoff_parent-canopy.json"
    observed = read(diagnostic)
    require(observed["kind"] == "snapshot_entry_mismatch" and observed["component"] == "prefix" and observed["index"] == 0,
            "diagnostic did not identify the precise corrupt ancestry entry")
    good, changed = (json.loads(observed[key]["jsonPrefix"]) for key in ("left", "right"))
    require(good["rawSha256"] != changed["rawSha256"] and good["height"] == changed["height"] == 0
            and diagnostic.stat().st_size <= 16 * 1024 and not any((mismatch / "snapshots").iterdir()),
            "the mismatch diagnostic was not useful and bounded, or scratch survived")
    receipt = {"schemaVersion": 1, "status": "passed", "scope": "configured Regtest only; no Mainnet validation claim",
               "runnerSha256": sha(args.runner), "pairs": pairs, "mismatch": {**invocation, "height": parent,
               "label": "handoff_parent", "diagnostic": str(diagnostic), "diagnosticSha256": sha(diagnostic),
               "scratchRemoved": True}}
    (args.output / "retention-verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "fixtures": list(pairs), "mismatch": str(diagnostic)}))
    return 0


if __name__ == "__main__":
    if sys.argv[1:2] == ["proxy"]:
        raise SystemExit(proxy(sys.argv[2], int(sys.argv[3]), sys.argv[4:]))
    raise SystemExit(main())
