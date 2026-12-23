"""Replay frozen retained acceptance requests with native and local PQ providers."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CASES = ("isolates-00-h600", "isolates-01-h601-forward-reference", "isolates-02-h601",
         "isolates-03-h602-bad-pq-signature", "isolates-04-h602")


def events(value):
    if isinstance(value, dict):
        if value.get("operation") == "verify" and "accepted" in value:
            yield value
        for child in value.values():
            yield from events(child)
    elif isinstance(value, list):
        for child in value:
            yield from events(child)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--worker", type=Path, required=True)
    parser.add_argument("--campaign", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    recorded = json.loads((args.campaign / "isolates.run.json").read_text())
    command = [str(args.worker.resolve())] + recorded["argv"][1:]
    command[2] = str(ROOT / "profiles/configured-regtest-nu7.json")
    requests = [json.loads((args.campaign / (name + ".request.json")).read_text()) for name in CASES]
    expected = [json.loads((args.campaign / (name + ".json")).read_text()) for name in CASES]
    results = {}
    for mode in ("native", "local"):
        argv = command[:1] + (["--local-bonsai"] if mode == "local" else []) + command[1:]
        start = time.monotonic()
        with tempfile.TemporaryFile(mode="w+") as stderr:
            process = subprocess.Popen(argv, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                       stderr=stderr, text=True)
            initial = json.loads(process.stdout.readline())
            previous = initial
            rows = []
            for request in requests:
                wire = dict(request, session=previous["session"], generation=previous["generation"])
                process.stdin.write(json.dumps(wire, sort_keys=True, separators=(",", ":")) + "\n")
                process.stdin.flush()
                line = process.stdout.readline()
                if not line:
                    raise RuntimeError(f"{mode}: worker exited before reply")
                previous = json.loads(line)
                rows.append(previous)
            stale = dict(requests[-1], session=previous["session"] + 1,
                         generation=previous["generation"])
            process.stdin.write(json.dumps(stale, sort_keys=True, separators=(",", ":")) + "\n")
            process.stdin.flush()
            stale_reply = json.loads(process.stdout.readline())
            if (stale_reply["status"], stale_reply["reason"]) != ("stale", "session/generation"):
                raise ValueError(f"{mode}: foreign session was not refused")
            if stale_reply["observed"] != previous["observed"] or stale_reply["attempts"]:
                raise ValueError(f"{mode}: stale request changed state or invoked providers")
            process.stdin.close()
            status = process.wait(timeout=1800)
            stderr.seek(0)
            diagnostic = stderr.read()
        seconds = time.monotonic() - start
        (args.output / (mode + "-acceptance.raw.jsonl")).write_text(
            "".join(json.dumps(x) + "\n" for x in [initial] + rows + [stale_reply]))
        (args.output / (mode + "-acceptance.stderr")).write_text(diagnostic)
        if status:
            raise RuntimeError(f"{mode}: exit {status}: {diagnostic}")
        for name, old, actual in zip(CASES, expected, rows, strict=True):
            for field in ("status", "reason", "height", "phase", "progress", "observed"):
                if actual[field] != old[field]:
                    raise ValueError(f"{mode}/{name}: changed {field}: {actual[field] if field != 'observed' else '<state>'!r} != {old[field] if field != 'observed' else '<state>'!r}")
        bad = list(events(rows[3]["attempts"]))
        good = list(events(rows[4]["attempts"]))
        if not any(x["accepted"] is False for x in bad) or not any(x["accepted"] is True for x in good):
            raise ValueError(f"{mode}: missing reached invalid/valid signature")
        if rows[3]["observed"] != rows[2]["observed"]:
            raise ValueError(f"{mode}: invalid signature changed state")
        results[mode] = {"seconds": seconds, "argv": argv, "rows": rows,
                         "stale": stale_reply, "stderr": diagnostic}
    for a, b in zip(results["native"]["rows"], results["local"]["rows"], strict=True):
        for field in ("status", "reason", "height", "phase", "progress", "observed"):
            if a[field] != b[field]:
                raise ValueError(f"native/local {field} mismatch")
    report = {"workerSha256": hashlib.sha256(args.worker.read_bytes()).hexdigest(),
              "requestNames": CASES, "requests": requests, "results": results}
    (args.output / "acceptance.json").write_text(json.dumps(report, indent=2) + "\n")
    print("passed native/local invalid and valid PQ acceptance with post-state")


if __name__ == "__main__":
    main()
