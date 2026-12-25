#!/usr/bin/env python3
"""Extract a relocatable shielded-only slice from the pinned original campaign."""

import argparse
import hashlib
import json
from pathlib import Path


PROFILE = "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e"
PARENT = "f7b86e8071a6f3fe70f5d0a151e9d06392452d71ef74e0baacb35cca9dcd3df4"
CASES = (
    ("h601", "expired-09", "f75025bf6f985b0990cbc4b4d2ca96255a82d3944a206a6861c62530e284763e",
     "f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc", "ok"),
    ("h602", "expired-14", "01dca9bcdf75c13ac5c53046212a50d316bfc2b14450d8c56dda0d2a4d11c01f",
     "3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb", "ok"),
    ("h603-bad-old-binding", "expired-15", "5907c9837edd2c2f9bfd5ae35ae48733fbaa6d1315372b67ea83ca48d110af0e",
     "5102e5378ced12c31eb94565d21b9170bbe6397b61f144e4c08ab3ba233a2778", "rejected"),
    ("h603", "expired-16", "274f0a40462d6d2e9e8a792edb725e6a1c27211d7a1baf915622ed93003c6ea9",
     "79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098", "ok"),
)


def require(truth, what):
    if not truth:
        raise ValueError(what)


def pinned(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, f"identity: {path.name}")
    return raw


def published(result):
    return result["observed"]["historical"]["snapshot"][0]["state"]


def capture(original, profile, out):
    previous = published(json.loads(pinned(original / "Campaign/expired-07-h600.json", PARENT)))
    out.mkdir()
    (out / "configured-regtest-nu7.json").write_bytes(pinned(profile, PROFILE))
    for name, prefix, campaign_hash, source_hash, status in CASES:
        campaign = original / "Campaign" / f"{prefix}-{name}.json"
        raw = pinned(original / "MixedFixtures" / f"{name}.raw", source_hash)
        retained = json.loads(pinned(campaign, campaign_hash))
        cmd = json.loads(campaign.with_suffix(".request.json").read_bytes())
        require(cmd["blocks"][-1]["sourceHex"].lower() == raw.hex(), f"source/command: {name}")
        attempt, = retained["attempts"]
        resolution = attempt["resolution"]
        parent = resolution["parent"]
        require(retained["status"] == attempt["status"] == status, f"verdict: {name}")
        require(parent["context"]["profile"] == PROFILE and previous["tip"] == attempt["parent"]
                and raw[4:36].hex() == parent["context"]["parentId"]
                and int(parent["context"]["height"]) == attempt["height"] == previous["height"] + 1,
                f"predecessor: {name}")
        require(resolution["deposits"] == "0", f"funding scope: {name}")
        shielded = attempt["shielded"]
        require(shielded and all(x["request"] == x["response"]["request"] for x in shielded), f"exchange: {name}")
        (out / f"{name}.raw").write_bytes(raw)
        witness = {"job": attempt["generation"], "parentHistory": previous["history"]["root"],
                   "parent": parent, "subsidy": resolution["subsidy"], "shielded": shielded,
                   "sourceSha256": source_hash, "origin": f"Campaign/{campaign.name}",
                   "originSha256": campaign_hash}
        (out / f"{name}.json").write_text(json.dumps(witness, sort_keys=True, separators=(",", ":")) + "\n")
        if status == "ok":
            previous = published(retained)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, help="retained transition query worker artifact")
    parser.add_argument("profile", type=Path)
    parser.add_argument("out", type=Path, help="new output directory")
    args = parser.parse_args()
    capture(args.original, args.profile, args.out)


if __name__ == "__main__":
    main()
