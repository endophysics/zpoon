"""Exercise local and native PQ drivers on frozen signed and budget requests."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

import v7_pq_cases as cases
import v7_pq_reference as reference

ROOT = Path(__file__).resolve().parents[1]
IDS = ("pq-signed-single", "pq-invalid-not-signed", "pq-signed-two-pq",
       "pq-signed-repeated", "pq-late-refusal", "pq-empty-checksig",
       "pq-budget-exhausted", "pq-signed-cap-20", "pq-signed-cap-21",
       "pq-sha256", "pq-hash256")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--probe", type=Path, required=True)
    p.add_argument("--native", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    by_id = {ident: q for ident, _, q in cases.rows()}
    requests = [by_id[i] for i in IDS]
    expected = [reference.expected(q) for q in requests]
    sha = hashlib.sha256(a.native.read_bytes()).hexdigest()
    lock = hashlib.sha256((ROOT / "crates/bonsai-native/Cargo.lock").read_bytes()).hexdigest()
    outputs = {}
    for mode in ("native", "local"):
        argv = [str(a.probe.resolve()), str(a.native.resolve()), sha, lock]
        if mode == "local":
            argv += ["--local-bonsai"]
        start = time.monotonic()
        run = subprocess.run(argv, cwd=ROOT / "lean",
                             input="".join(json.dumps(q) + "\n" for q in requests),
                             text=True, capture_output=True, timeout=600, check=True)
        rows = [json.loads(line) for line in run.stdout.splitlines()]
        if run.stderr or len(rows) != len(requests):
            raise ValueError(f"{mode}: bad framing or provider diagnostic: {run.stderr}")
        for ident, actual, want in zip(IDS, rows, expected, strict=True):
            if actual != want:
                raise ValueError(f"{mode}/{ident}: differs from independent source reference")
        outputs[mode] = {"seconds": time.monotonic() - start, "rows": rows, "argv": argv}
    if outputs["native"]["rows"] != outputs["local"]["rows"]:
        raise ValueError("native and local VM observations differ")
    rows = dict(zip(IDS, outputs["local"]["rows"], strict=True))
    for name in ("pq-empty-checksig", "pq-budget-exhausted"):
        records = rows[name].get("coverage", rows[name].get("attempts", []))
        if any(e["operation"] == "verify" for r in records for e in r["events"]):
            raise ValueError(f"{name} incorrectly called verifier")
    # An unavailable native worker must not be used as a fallback for local
    # Bonsai. Conversely the separate SHA operation still needs that worker.
    missing = str((a.output / "intentionally-missing-native").resolve())
    controls = {}
    for mode, ident in (("native", "pq-signed-single"), ("local", "pq-signed-single"),
                        ("local", "pq-sha256")):
        argv = [str(a.probe.resolve()), missing, sha, lock]
        if mode == "local":
            argv += ["--local-bonsai"]
        result = subprocess.run(argv, cwd=ROOT / "lean", input=json.dumps(by_id[ident]) + "\n",
                                text=True, capture_output=True, timeout=60, check=True)
        reply = json.loads(result.stdout)
        if mode == "local" and ident == "pq-signed-single":
            if reply != reference.expected(by_id[ident]):
                raise ValueError("local verification unexpectedly needed native Bonsai")
        elif reply.get("error") != "capability":
            raise ValueError(f"{mode}/{ident}: missing native capability was not reported")
        controls[mode + "/" + ident] = reply
    a.output.joinpath("vm.json").write_text(json.dumps({"requests": requests, "expected": expected,
        "outputs": outputs, "controls": controls, "binarySha256": sha, "lockSha256": lock}, indent=2) + "\n")
    print(f"passed {len(IDS)} source-bound native/local VM cases")


if __name__ == "__main__":
    main()
