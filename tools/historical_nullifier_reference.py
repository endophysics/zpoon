"""Compare the actual V4 nullifier projection with pinned Zebra spend_conflicts."""
from __future__ import annotations

import json
from pathlib import Path

from nullifier_cases import CANOPY_CROSS_POOL, SAPLING_CROSS_POOL
from observations import canonical_hash, identity
from qualification import require

SCOPE = "synthetic-v4-spend-conflicts"
ENTRYPOINT = "zebra_consensus::transaction::check::spend_conflicts"
COMPARISON_CASES = {
    SAPLING_CROSS_POOL: None,
    CANOPY_CROSS_POOL: None,
    "nullifier-sprout-ordinary-intra-transaction": "DuplicateSproutNullifier",
    "nullifier-sapling-ordinary-intra-transaction": "DuplicateSaplingNullifier",
}


def seal_inputs(path: Path, candidates: dict) -> tuple[dict, list[dict]]:
    inputs = []
    for name in COMPARISON_CASES:
        if name not in candidates:
            continue
        tx, = candidates[name]["decoded"]["transactions"]
        require(tx["version"] == 4 and not tx["inputs"] and tx["orchard"] is None
                and tx["consensusBranchId"] is None and tx["authDigest"] is None,
                f"{name}: Zebra nullifier comparison requires a shielded-only V4 projection")
        inputs.append({"id": name,
                       "sprout": [[f"{int(value):064x}" for value in js["nullifiers"]] for js in tx["sprout"]],
                       "sapling": [f"{int(spend['nullifier']):064x}" for spend in tx["sapling"]]})
    require(inputs, "Zebra nullifier comparison requires at least one selected V4 witness")
    with path.open("x", encoding="utf-8") as stream:
        json.dump(inputs, stream, separators=(",", ":"))
        stream.write("\n")
    return identity(path), inputs


def compare(inputs: list[dict], candidates: dict, reference: dict, expected: dict) -> list[dict]:
    require(reference.get("schemaVersion") == 1 and reference.get("scope") == SCOPE,
            "wrong Zebra nullifier comparison scope")
    observations = reference.get("observations")
    require(isinstance(observations, list) and [row["id"] for row in observations] == [row["id"] for row in inputs],
            "Zebra nullifier observations do not match the input inventory")
    rows = []
    for request, zebra in zip(inputs, observations, strict=True):
        name = request["id"]
        decoded = {"version": 4, "transparentOutpoints": [],
                   "sprout": [value for pair in request["sprout"] for value in pair],
                   "sapling": request["sapling"], "orchard": [], "ironwood": []}
        require(zebra["decoded"] == decoded, f"{name}: different input reached Zebra spend_conflicts")
        lean = candidates[name]
        model = expected[name]["expected"]["ordered"]
        category = COMPARISON_CASES[name]
        require(model["outcome"] == ("accept" if category is None else "reject")
                and (category is None or (model["stage"], model.get("reason")) == ("transaction-checks", "duplicate-nullifier")),
                f"{name}: source category does not match the independent model")
        require(lean["observed"]["ordered"] == model, f"{name}: Lean did not reach the expected nullifier observation")
        require(zebra["observed"] == {"stage": ENTRYPOINT, "outcome": model["outcome"], "category": category},
                f"{name}: unexpected Zebra spend_conflicts result: {zebra['observed']!r}")
        rows.append({"id": name, "obligation": lean["obligation"], "expectedOrigin": lean["expectationOrigin"],
                     "expectedSha256": lean["expectedSha256"], "commonInputSha256": canonical_hash(decoded),
                     "candidate": {"decoded": lean["decoded"], "observed": lean["observed"]["ordered"]},
                     "reference": zebra})
    return rows


def source_identity(root: Path) -> dict:
    pin = root / "requirements/vendor-zebra.json"
    return {"revision": json.loads(pin.read_bytes())["revision"], "pin": identity(pin),
            "entrypoint": ENTRYPOINT,
            "files": [identity(root / "vendor/zebra/zebra-consensus/src" / name)
                      for name in ("transaction/check.rs", "transaction.rs")]}
