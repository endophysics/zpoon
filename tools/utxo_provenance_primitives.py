#!/usr/bin/env python3
"""Line-oriented SHA-256/BLAKE2b-256 interpreter for the mixed Lean probe."""

import hashlib
import json
import sys


def exchange(frame):
    primitive = frame["primitive"]
    if primitive not in {"sha256", "blake2b256"}:
        raise ValueError(f"unknown primitive: {primitive}")
    replies = []
    for request in frame["requests"]:
        message = bytes.fromhex(request["input"])
        if primitive == "sha256":
            digest = hashlib.sha256(message)
        else:
            person = bytes.fromhex(request["personalization"])
            if len(person) != 16:
                raise ValueError("BLAKE2b personalization must have 16 bytes")
            digest = hashlib.blake2b(message, digest_size=32, person=person)
        replies.append({**request, "digest": digest.hexdigest()})
    return replies


def main():
    for line in sys.stdin:
        print(json.dumps(exchange(json.loads(line)), separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
