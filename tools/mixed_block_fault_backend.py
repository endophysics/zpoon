"""Alter one reply batch in a selected block invocation, after the pinned primitive runs."""
from __future__ import annotations

import json
import subprocess
import sys


def main(backend: str, job: str, stage: str, occurrence: str, fault: str) -> None:
    wire = sys.stdin.buffer.read()
    requests = json.loads(wire)
    process = subprocess.run([backend], input=wire, capture_output=True, check=True)
    slot = next((index for index, row in enumerate(requests)
                 if row["job"] == int(job) and row["stage"] == stage
                 and row.get("occurrence") == (None if occurrence == "-" else int(occurrence))), None)
    if slot is None:
        sys.stdout.buffer.write(process.stdout)
        return
    replies = json.loads(process.stdout)
    peer = 1 if slot == 0 else 0
    if fault == "missing":
        # An intact prefix reaches the cardinality check rather than a shifted echo.
        del replies[slot:]
    elif fault == "duplicate":
        replies[slot] = replies[peer]
    elif fault == "reordered":
        replies[slot], replies[peer] = replies[peer], replies[slot]
    elif fault == "foreign":
        replies[slot]["job"] += 1
    elif fault == "other-occurrence":
        replies[slot]["occurrence"] -= 1
    elif fault == "v5-echo":
        del replies[slot]["version"]
    elif fault == "width":
        replies[slot]["digest"] = replies[slot]["digest"][2:]
    elif fault == "false-digest":
        original = bytes.fromhex(replies[slot]["digest"])
        replies[slot]["digest"] = (bytes((original[0] ^ 1,)) + original[1:]).hex()
    else:
        raise ValueError(f"unknown mixed-block fault: {fault}")
    json.dump(replies, sys.stdout)


if __name__ == "__main__":
    main(*sys.argv[1:])
