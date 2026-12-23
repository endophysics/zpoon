"""Focused concrete Bonsai qualification against frozen fixtures and native verifier.

This never signs or mines fixtures. The operation counts are from the independent
Python reconstruction, not runtime instrumentation of the Lean executable.
"""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import time

import v7_pq_bonsai as reference

ROOT = Path(__file__).resolve().parents[1]


def exchange(executable, request):
    start = time.monotonic()
    run = subprocess.run([str(executable)], input=json.dumps(request) + "\n", text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=300)
    elapsed = time.monotonic() - start
    lines = run.stdout.splitlines()
    if len(lines) != 1 or run.stderr:
        raise ValueError(f"bad reply from {executable}: {run.stderr}")
    return json.loads(lines[0]), elapsed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", type=Path, required=True)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--upstream-vectors", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    fixtures = json.loads((ROOT / "fixtures/v7-pq/signatures.json").read_text())
    report = {"fixtureSha256": hashlib.sha256((ROOT / "fixtures/v7-pq/signatures.json").read_bytes()).hexdigest(),
              "probeSha256": hashlib.sha256(args.probe.read_bytes()).hexdigest(),
              "nativeSha256": hashlib.sha256(args.native.read_bytes()).hexdigest(),
              "hashes": [], "signatures": []}
    domains = {"s-tree": (hashlib.blake2s, bytes(8), 32),
               "s-wot": (hashlib.blake2s, b"ZPQWOTv1", 32),
               "b-tree": (hashlib.blake2b, bytes(16), 64),
               "b-message": (hashlib.blake2b, b"ZPQMSGv1" + bytes(8), 64),
               "b-digest": (hashlib.blake2b, b"ZPQDGSv1" + bytes(8), 64)}
    for domain, (fn, person, size) in domains.items():
        for n in (0, 1, 63, 64, 65, 127, 128, 129, 257):
            data = bytes(i % 256 for i in range(n))
            request = {"operation": "hash", "domain": domain, "input": data.hex()}
            actual, elapsed = exchange(args.probe, request)
            expected = fn(data, person=person, digest_size=size).hexdigest()
            if actual != {"output": expected}:
                raise ValueError(f"hash mismatch {domain}/{n}")
            report["hashes"].append({"domain": domain, "bytes": n, "expected": expected,
                                     "actual": actual, "seconds": elapsed})
    requests = []
    for name, case in fixtures["cases"].items():
        for index, signature in enumerate(case["signatures"]):
            key = case["secondKey"] if name == "threshold" and index == 1 else case["key"]
            message = case["messages"][0 if name == "threshold" else index]
            requests.append((f"{name}-{index}", dict(key=key, message=message,
                            context=case["context"], signature=signature), True))
    kat_path = args.upstream_vectors / "kat.json"
    kat = json.loads(kat_path.read_text())
    report["upstreamKatSha256"] = hashlib.sha256(kat_path.read_bytes()).hexdigest()
    kat_cases = {"kat-" + case["name"]: case for case in kat["cases"]}
    if "kat-second-counter-in-layer-0" not in kat_cases:
        raise ValueError("missing nonminimal-counter vector")
    for case in kat["cases"]:
        requests.append(("kat-" + case["name"], {
            "key": case["public_key"], "message": case["message"],
            "context": case["context"], "signature": case["signature"]}, case["valid"]))
    for index in range(130, 140):
        requests.append((f"binary-{index}", {
            "key": (args.upstream_vectors / "pk.bin").read_bytes().hex(),
            "message": (args.upstream_vectors / f"{index}.msg").read_bytes().hex(),
            "context": "", "signature": (args.upstream_vectors / f"{index}.sig").read_bytes().hex()}, True))
    original = requests[0][1]
    bad = dict(original)
    raw = bytearray.fromhex(bad["signature"]); raw[0] ^= 1
    bad["signature"] = raw.hex()
    requests.append(("tampered-signature", bad, False))
    bad = dict(original); bad["context"] = b"ZcashX".hex()
    requests.append(("wrong-context", bad, False))
    for name, fields, expected in requests:
        calls = []
        trace = reference.inspect(*(bytes.fromhex(fields[k]) for k in
                                    ("key", "message", "context", "signature")), calls)
        if trace["accepted"] != expected:
            raise ValueError(f"fixture expectation changed: {name}")
        case = kat_cases.get(name, {})
        if "fors_leaves" in case:
            intermediates = {"fors_leaves": trace["fors_leaves"],
                "hypertree_index": trace["hypertree_index"], "fors_public_key": trace["fors_public_key"],
                "layer_roots": [x["root"] for x in trace["layers"]],
                "one_time_counters": [x["counter"] for x in trace["layers"]]}
            if any(case[k] != v for k, v in intermediates.items()):
                raise ValueError(f"upstream intermediate mismatch: {name}")
        native, native_seconds = exchange(args.native, {"binding": {}, "operation": "verify", **fields})
        if native.get("accepted") != expected or native.get("request") != {"binding": {}, "operation": "verify", **fields}:
            raise ValueError(f"native mismatch: {name}")
        actual, seconds = exchange(args.probe, {"operation": "verify", **fields})
        roots = None if trace["stage"] != "root" else [trace["fors_public_key"]] + [x["root"] for x in trace["layers"]]
        if actual != {"accepted": expected, "roots": roots}:
            raise ValueError(f"concrete mismatch: {name}")
        report["signatures"].append({"name": name, "request": fields, "actual": actual,
            "native": native, "seconds": seconds, "nativeSeconds": native_seconds,
            "referenceHashCalls": {"short": sum(len(c[0]) == 8 for c in calls),
                                   "long": sum(len(c[0]) == 16 for c in calls)},
            "referenceStage": trace["stage"], "referenceRoots": roots,
            "counters": [layer["counter"] for layer in trace.get("layers", [])]})
    report["childrenPeakRssPlatformUnits"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    report["rssMeaning"] = "maximum over child processes, bytes on macOS and KiB on Linux"
    (args.output / "differential.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"passed {len(report['hashes'])} hashes, {len(report['signatures'])} signatures")


if __name__ == "__main__":
    main()
