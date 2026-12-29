#!/usr/bin/env python3
"""Exercise the local JSONL worker with retained fix01-worker/focus evidence."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from nu8_acceptance_exact import exact


def retained(path, identity):
    data = path.read_bytes()
    if len(data) != identity["bytes"] or hashlib.sha256(data).hexdigest() != identity["sha256"]:
        raise ValueError(f"{path.name} differs from its retained producer identity")
    return data.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("focus", type=Path, help="retained fix01-worker/focus directory")
    args = parser.parse_args()
    run = json.loads((args.focus / "run.json").read_text())
    production = run["processes"]["production"]
    requests = retained(args.focus / "production.requests", production["files"]["requests"])
    fixtures = {meta["case"]: json.loads(line) for meta, line in zip(production["samples"], requests, strict=True)}
    original = fixtures["valid-serial"]
    block_hash = hashlib.sha256((args.focus / "h601.raw").read_bytes()).hexdigest()
    if original["group"]["source"] != block_hash or original["group"]["occurrence"] != 3:
        raise ValueError("retained group does not identify the original H601 occurrence")
    members = original["members"]
    if [m["index"] for m in members] != [0, 1] or any(
        members[0][field] == members[1][field] for field in ("key", "message")
    ):
        raise ValueError("expected the two original distinct key/message occurrences")
    keys = {"operation": "keys", "members": [{k: m[k] for k in ("index", "key")} for m in members]}
    prefix = {"operation": "prefix", "members": members}
    individual = {"operation": "individual", "members": members}
    fills = retained(args.focus / "test.fills", run["processes"]["test"]["files"]["fills"])
    first = json.loads(fills[0])[0]["provided"]
    second = "ff" * 16
    zero = "00" * 16
    batch = {"operation": "aggregate", "members": members, "allocation": first + second}

    def reply(verdict=None, count=None, abort=None):
        return {"aggregate": verdict, "randomBytes": count, "abort": abort}

    malformed = fixtures["malformed-after-valid-prefix"]["members"]
    middle = [*malformed, {**members[0], "index": 2}]
    no_prefix = [{**malformed[1], "index": 0}, {**members[0], "index": 1}]
    cases = [
        ("original-keys", keys, {"admitted": True}),
        ("keys-refuse-signature-payload", {**keys, "members": members}, {"error": "missing or unexpected fields"}),
        ("keys-refuse-identity", {**keys, "members": [{"index": 0, "key": "00" * 32}]},
         {"error": "invalid Action randomized key"}),
        ("original-prefix", prefix, {"prefix": 2}),
        ("original-equation", batch, reply(True, 32)),
        ("original-individuals", individual, {"individual": [True, True]}),
        ("malformed-middle-prefix", {**prefix, "members": middle}, {"prefix": 1}),
        ("malformed-middle-negative", {**batch, "members": middle, "allocation": first}, reply(False, 16)),
        ("screening-before-malformed-negative", {**batch, "members": middle, "allocation": zero},
         reply(None, 16, "drawCheck")),
        ("retain-malformed-prefix", {**batch, "members": middle[2:], "history": first,
                                      "allocation": first}, reply(None, 16, "drawCheck")),
        ("malformed-first-no-draw", {**batch, "members": no_prefix, "allocation": ""}, reply(False, 0)),
        ("extent-not-truncated", {**batch, "allocation": first}, reply(abort="allocationSize")),
        ("zero-draw", {**batch, "allocation": first + zero}, reply(None, 32, "drawCheck")),
        ("same-chunk-repeat", {**batch, "allocation": first + first}, reply(None, 32, "drawCheck")),
        ("prior-chunk-repeat", {**batch, "members": members[1:], "allocation": first,
                                 "history": first}, reply(None, 16, "drawCheck")),
        ("empty-group-refused", {**prefix, "members": []}, {"error": "expected 1–16 members"}),
        ("action-identity-key-refused", {**prefix, "members": [{**members[0], "key": "00" * 32}]},
         {"error": "invalid Action randomized key"}),
        ("invalid-history-refused", {**batch, "members": members[1:], "allocation": second,
                                      "history": zero}, {"error": "invalid group draw history"}),
        ("healthy-after-refusal", {**batch, "members": members[1:], "allocation": second,
                                   "history": first}, reply(True, 16)),
    ]
    for i in range(2):
        wrong = fixtures[f"wrong-message-{i}-serial"]["members"]
        expected = [i != j for j in range(2)]
        cases.extend([
            (f"wrong-message-{i}-equation", {**batch, "members": wrong}, reply(False, 32)),
            (f"wrong-message-{i}-individuals", {**individual, "members": wrong}, {"individual": expected}),
        ])

    exchanges = []
    for epoch, (name, request, result) in enumerate(cases, 1):
        invocation = dict(session="0" * 32, epoch=epoch, plan=block_hash, operation=request["operation"], serial=None,
                          start=request["members"][0]["index"] if request["members"] else 0,
                          count=len(request["members"]))
        exchanges.append((name, dict(invocation=invocation, request=request), dict(invocation=invocation, result=result)))

    root = Path(__file__).resolve().parents[1]
    command = ["lake", "--offline", "env", "lean", "--run", "Tests/NU8LocalSpendWorker.lean"]
    result = subprocess.run(command, cwd=root / "lean", check=True, text=True, capture_output=True,
                            input="".join(json.dumps(request) + "\n" for _, request, _ in exchanges), timeout=30)
    if result.stderr:
        raise RuntimeError(result.stderr)
    for (name, request, expected), line in zip(exchanges, result.stdout.splitlines(), strict=True):
        observed = json.loads(line)
        exact(observed, expected, name)
        print(json.dumps({"case": name, "source": block_hash, "request": request, "reply": observed}))


if __name__ == "__main__":
    main()
