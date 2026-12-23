"""Exercise the local verifier in retained branch selection and publication."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

import nu8_selection_scenarios as cases
from nu8_selection_campaign import request
from bonsai_acceptance_qualification import events

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--worker", type=Path, required=True)
    p.add_argument("--evidence", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    recorded = json.loads((a.evidence / "Campaign/isolates.run.json").read_text())
    blocks = cases.originals(ROOT, a.evidence, "legacy")
    script = cases.Script(blocks)
    script.policy()
    script.admit("h600")
    script.admit("h601", "h600")
    script.admit("h602", "h601")
    script.plan("plan-signed")
    script.publish("publish-signed", "h602", 3)
    base = [str(a.worker.resolve()), "--legacy-h600", str(ROOT / "profiles/configured-regtest-nu7.json")]
    base += recorded["argv"][3:] + ["599"]
    results = {}
    for mode in ("native", "local"):
        argv = base[:1] + (["--local-bonsai"] if mode == "local" else []) + base[1:]
        start = time.monotonic()
        with tempfile.TemporaryFile(mode="w+") as stderr:
            worker = subprocess.Popen(argv, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                      stderr=stderr, text=True)
            reply = json.loads(worker.stdout.readline())
            if reply["status"] != "checked":
                raise ValueError(f"{mode}: genesis not checked")
            rows = []
            for step in script.steps:
                saved = (reply["ticket"] or {}).get("owner")
                wire = request(step, reply["owner"], saved, {})
                worker.stdin.write(wire.decode()); worker.stdin.flush()
                line = worker.stdout.readline()
                if not line:
                    raise RuntimeError(f"{mode}: worker exited at {step.label}")
                reply = json.loads(line)
                if reply["status"] != step.status:
                    raise ValueError(f"{mode}/{step.label}: {reply['status']} != {step.status}")
                rows.append({"label": step.label, "request": json.loads(wire), "reply": reply})
            worker.stdin.close()
            status = worker.wait(timeout=1800)
            stderr.seek(0); diagnostic = stderr.read()
        if status:
            raise RuntimeError(f"{mode}: worker exited {status}: {diagnostic}")
        selected = next(r["reply"] for r in rows if r["label"] == "checked-h602")
        if not any(e["accepted"] is True for e in events(selected["attempts"])):
            raise ValueError(f"{mode}: selected signed block did not call verifier")
        published = rows[-1]["reply"]
        if published["height"] != 602 or published["progress"] != 3 or published["state"] is None:
            raise ValueError(f"{mode}: signed branch was not published")
        results[mode] = {"seconds": time.monotonic() - start, "argv": argv,
                         "rows": rows, "stderr": diagnostic}
    for left, right in zip(results["native"]["rows"], results["local"]["rows"], strict=True):
        for field in ("status", "rank", "height", "phase", "tip", "work", "progress", "state"):
            if left["reply"][field] != right["reply"][field]:
                raise ValueError(f"{left['label']}: native/local {field} differs")
    a.output.joinpath("selection.json").write_text(json.dumps({"workerSha256": hashlib.sha256(a.worker.read_bytes()).hexdigest(),
        "results": results}, indent=2) + "\n")
    print("passed signed local/native retained selection and publication")


if __name__ == "__main__":
    main()
