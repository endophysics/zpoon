#!/usr/bin/env python3
"""Check the complete scoped witness-to-observation join without native binaries."""

import argparse
from collections import Counter
import json
from pathlib import Path

from capture import CASES, PROFILE, pinned, require


JOBS = {
    "h601": ["v7:ironwood:3"],
    "h602": ["v7:ironwood:0"],
    "h603-bad-old-binding": ["old:sapling:1", "old:orchard:1"],
    "h603": ["old:sapling:1", "old:orchard:1"],
}
# Bind retained parent context and native exchange together, not just the
# origin label in a mutable file and an equal copy in the observation.
RESOLVED = {
    "h601": "80c9eee674f06ab59735a373dc3e752b1c58e6586fa39c6a036e51af246aea44",
    "h602": "077de45f1e677a2f2d211c9e6737a513fef1b711f7741f02af11e5e53f6072ac",
    "h603-bad-old-binding": "d37e1963d0b172ecdfecaabec5a8c5e9fa01a06c77d2c6cf1844f38f110a5d92",
    "h603": "2a9c655a8e59b2ce59445114724406e8dd3d928628161e804b07cf994d5ad97e",
}
CORRESPONDENCE = "provider: shielded concrete correspondence"
CONTROLS = Counter({
    ("common-message substitution", CORRESPONDENCE): 2,
    ("missing job", CORRESPONDENCE): 2,
    ("same-pool foreign key repaired in binding receipt", CORRESPONDENCE): 1,
    ("same-pool foreign signatures with local proof row and key", CORRESPONDENCE): 1,
    ("Ironwood key in Orchard binding receipt", CORRESPONDENCE): 1,
    ("raw-point roles", "identity cv folded; identity rk/epk and sign-only epk refused"): 1,
    ("healthy continuation", "accepted"): 1,
})


def check(root, log):
    pinned(root / "configured-regtest-nu7.json", PROFILE)
    observed = [json.loads(s) for s in log.read_text().splitlines()]
    seen_cases = [o for o in observed if "case" in o]
    require([o["case"] for o in seen_cases] == [case[0] for case in CASES], "case inventory")
    seen_controls = [o for o in observed if "control" in o]
    require(Counter((o["control"], o["outcome"]) for o in seen_controls) == CONTROLS, "control inventory")
    require(observed[-1] == {"control": "healthy continuation", "outcome": "accepted"}, "continuation order")
    require(len(observed) == len(seen_cases) + len(seen_controls), "unknown observations")
    for (name, prefix, origin, source, status), row in zip(CASES, seen_cases, strict=True):
        pinned(root / f"{name}.raw", source)
        witness = json.loads(pinned(root / f"{name}.json", RESOLVED[name]))
        require(witness["origin"] == f"Campaign/{prefix}-{name}.json" and witness["originSha256"] == origin,
                f"case origin: {name}")
        require(row["sourceSha256"] == witness["sourceSha256"] == source, f"case bytes: {name}")
        expected = "accepted" if status == "ok" else "invalid"
        require(row["default"] == row["concrete"] == expected and row["jobs"] == JOBS[name], f"verdict/owner: {name}")
        require(row["fresh"] == witness["shielded"] and len(row["fresh"]) == len(JOBS[name]), f"reply readback: {name}")
        for job, exchange in zip(JOBS[name], row["fresh"], strict=True):
            mode, pool, ordinal = job.split(":")
            request, reply = exchange["request"], exchange["response"]
            require(reply["request"] == request and pool == request["pool"]
                    and ordinal == str(request["scope"]["ordinal"]), f"request ownership: {name} {job}")
            mask = [call["accepted"] for call in reply["calls"]]
            require(mask and (mask == [True] * len(mask) if status == "ok" or pool != "orchard"
                              else mask == [True] * (len(mask) - 1) + [False]), f"verdicts: {name} {job}")
            if mode == "v7":
                signed = [call["args"]["message"] for call in reply["calls"] if call["args"]["kind"] == "signature"]
                require(len(signed) == len(set(signed)) == 3, f"per-site messages: {name}")
    return {"cases": len(seen_cases), "controls": len(seen_controls), "status": "ok"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("observations", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.witnesses, args.observations), sort_keys=True))


if __name__ == "__main__":
    main()
