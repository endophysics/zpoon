"""Alter one reply batch in a selected block invocation, after the pinned primitive runs."""
from __future__ import annotations

import json
import subprocess
import sys


def main(backend: str, job: str, stage: str, occurrence: str, fault: str) -> None:
    wire = sys.stdin.buffer.read()
    requests = json.loads(wire)
    process = subprocess.run([backend], input=wire, capture_output=True, check=True)
    if not requests or not all(row["job"] == int(job) and row["stage"] == stage
                               and row.get("occurrence") == (None if occurrence == "-" else int(occurrence))
                               for row in requests):
        sys.stdout.buffer.write(process.stdout)
        return
    replies = json.loads(process.stdout)
    if fault == "missing":
        replies.pop()
    elif fault == "duplicate":
        replies[0] = replies[1]
    elif fault == "reordered":
        replies[0], replies[1] = replies[1], replies[0]
    elif fault == "foreign":
        replies[0]["job"] += 1
    elif fault == "width":
        replies[0]["digest"] = replies[0]["digest"][2:]
    elif fault == "false-digest":
        original = bytes.fromhex(replies[0]["digest"])
        replies[0]["digest"] = (bytes((original[0] ^ 1,)) + original[1:]).hex()
    else:
        raise ValueError(f"unknown mixed-block fault: {fault}")
    json.dump(replies, sys.stdout)


if __name__ == "__main__":
    main(*sys.argv[1:])
