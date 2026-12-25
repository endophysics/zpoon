"""Frozen issued inputs and original-byte derivation for the history campaign."""

from dataclasses import dataclass
from hashlib import sha256
from itertools import chain
import json
from pathlib import Path
import shutil
import sys

# Reuse the maintained historical source, strict wire, and Action readers.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "pallas"))
from history_cases import (  # noqa: E402
    ORIGIN, OWNER, OWNER_SHA256, PREFIX_FILE, PROFILE, PROFILE_FILE, ZEBRA,
    frame, frames, identity, require, sources,
)
from historical_checked import equal, wire  # noqa: E402
from orchard_action_reference import BundleExpectation, match_receipts, read_block  # noqa: E402
from utxo_provenance_reference import replay_original  # noqa: E402
import v6_reference  # noqa: E402

LAST = 429
ACTION_KINDS = {11, 15}
SELECTED = (412, 413, 415, 420, 424, 428, 429)
PAIRED = (413, 424, 428)
INITIALIZE = "initialize.jsonl"
ORIGINALS = "issued-originals.jsonl"
STATES = "issued-states.jsonl"
NATIVE_INPUTS = (PROFILE_FILE, PREFIX_FILE, OWNER, *(name for name in ORIGIN if name != "worker.stdout.raw"))
ISSUED = {
    INITIALIZE: {"bytes": 29754, "sha256": "1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76"},
    "script-history.input.jsonl": {"bytes": 9264100, "sha256": "f6461f66f0980c5b2594cee9deedc88f53ad40e4d783d70de982353102c6701e"},
    "script-history.stdout.jsonl": {"bytes": 66661150, "sha256": "496164db815bdc2a9dd23ce3da9a3b813ce0846fcdcccf33c92a60e36a9d9310"},
}
SLICES = {
    INITIALIZE: ISSUED[INITIALIZE],
    ORIGINALS: {"bytes": 7575347, "sha256": "ecdd6ff1bad82f8d507f03bcbffe91a50a95690060dc5fa57c6885a4498c2ce4"},
    STATES: {"bytes": 1342809, "sha256": "5e64880b2aa51dd8a1fcf6683c601502c36103d279534c6debe331bb37acfbba"},
}
SOURCE_FILES = (*SLICES, *NATIVE_INPUTS)


def same(got, expected, label: str) -> None:
    require(equal(got, expected), label)


def hash_bytes(raw: bytes) -> str:
    return sha256(raw).hexdigest()


def provenance() -> dict:
    return {
        "issued": "v56-followup/issued/output/history",
        "fullStreams": ISSUED, "retainedSlices": SLICES,
        "selection": "genesis and original H1..429, omitting issued Script challenges; states are projections",
        "actionNativeSourceStreams": {name: {"fullSha256": full, "sliceSha256": sliced}
                                      for name, (full, sliced) in ORIGIN.items()},
        "portableOwnerSha256": OWNER_SHA256, "profileSha256": PROFILE, "nativeRevision": ZEBRA,
    }


def state_projection(row: dict) -> dict:
    if "initialization" in row:
        return {key: row[key] for key in ("initialization", "installed", "modern")}
    return {"id": row["request"]["id"], **{key: row[key] for key in ("status", "before", "installed", "modern")}}


def stage(issued: Path, pins: Path, output: Path) -> dict:
    stream_dir = issued / "output/history"
    for name, pin in ISSUED.items():
        same(identity(stream_dir / name), pin, f"full issued {name} pin")
    output.mkdir()
    for name in NATIVE_INPUTS:
        shutil.copyfile(pins / name, output / name)
    shutil.copyfile(stream_dir / INITIALIZE, output / INITIALIZE)
    original_ids = {f"original-{height}" for height in range(1, LAST + 1)}
    for incoming, name in (("script-history.input.jsonl", ORIGINALS), ("script-history.stdout.jsonl", STATES)):
        with (stream_dir / incoming).open("rb") as stream, (output / name).open("wb") as retained:
            for i, line in enumerate(stream):
                row = frame(line)
                if row.get("request", {}).get("id") in original_ids or (name == STATES and i == 0):
                    retained.write(wire(state_projection(row)) if name == STATES else line)
                if row.get("request", {}).get("id") == f"original-{LAST}":
                    break
    history = load(output)
    return {"through": LAST, "installedTip": history.states[-1]["installed"]["tip"],
            "sourceCoverage": coverage(history)}


def action_receipts(original: dict) -> list[dict]:
    return [receipt for receipt in original["finalize"]["receipts"] if receipt["job"]["kind"] in ACTION_KINDS]


def raw_block(original: dict) -> bytes:
    return bytes.fromhex(original["request"]["sourceHex"])


def block_coordinates(raw: bytes) -> tuple[str, str, str]:
    _, header_end = v6_reference._header(raw, 0, len(raw))
    return (raw[4:36][::-1].hex(), sha256(sha256(raw[:header_end]).digest()).digest()[::-1].hex(), hash_bytes(raw))


def bundle_key(bundle: BundleExpectation) -> tuple[int, str]:
    return bundle.job["txIndex"], bundle.observation["pool"]


def derive(profile: bytes, height: int, original: dict, raw: bytes | None = None) -> list[BundleExpectation]:
    previous = {}
    for receipt in action_receipts(original):
        job = receipt["job"]
        at, outputs = job["txIndex"], job["previousOutputs"]
        if at in previous:
            same(previous[at], outputs, f"H{height} common per-transaction previous-output context")
        previous[at] = outputs
    return read_block(raw_block(original) if raw is None else raw,
                      profile_bytes=profile, height=height, previous_outputs=previous)


@dataclass(frozen=True)
class History:
    profile: bytes
    originals: list[dict]
    states: list[dict]
    bundles: dict[int, list[BundleExpectation]]
    coinbases: set[tuple[int, int]]

    def original(self, height: int) -> dict:
        return self.originals[height - 1]


def load(path: Path) -> History:
    for name, pin in SLICES.items():
        same(identity(path / name), pin, f"pinned issued slice {name}")
    profile, selected = sources(path)
    init = frame((path / INITIALIZE).read_bytes())
    originals, states = frames(path / ORIGINALS), frames(path / STATES)
    require(len(originals) == LAST and len(states) == LAST + 1, "issued causal prefix inventory")
    with (path / "prefix.stdin.raw").open("rb") as stream:
        next(stream)  # pinned prefix hello
        genesis = bytes.fromhex(frame(next(stream))["rawBlock"])
    rules = json.loads(profile)["consensus"]["subsidy"]
    trace = replay_original(chain((genesis,), map(raw_block, originals)), genesis=genesis,
                            maturity=rules["coinbaseMaturity"], max_money=rules["maxMoney"])
    parent = states[0]["installed"]["tip"]
    same([init["profileSha256"], init["block"]["hash"], trace.blocks[0].block_hash, states[0]["installed"]["height"]],
         [PROFILE, parent, parent, 0], "issued genesis binding")
    bundles = {}
    coinbases = set()
    for height, original in enumerate(originals, 1):
        request = original["request"]
        block = trace.blocks[height]
        raw = block.raw
        wire_parent, tip, digest = block.parent_hash, block.block_hash, block.raw_sha256
        same([request["id"], request["start"], request["limit"], request["parentHistoryRoot"], wire_parent],
             [f"original-{height}", 0, len(raw), None, parent], f"H{height} raw causal order")
        snapshot = states[height]
        same([snapshot["id"], snapshot["status"], snapshot["before"], snapshot["installed"]["height"],
              snapshot["installed"]["tip"], snapshot["modern"]["tip"]],
             [request["id"], "ok", states[height - 1]["installed"], height, tip, tip], f"H{height} issued publication")
        for receipt in original["finalize"]["receipts"]:
            job = receipt["job"]
            same([job[key] for key in ("height", "parentHash", "blockHash", "rawSha256", "profileSha256")],
                 [height, parent, tip, digest, PROFILE], f"H{height} issued receipt association")
            require(receipt["ok"] is True, f"H{height} issued original has refusing receipt")
        parent = tip
        bundles[height] = derive(profile, height, original, raw)
        match_receipts(bundles[height], original["finalize"]["receipts"])
        for bundle in bundles[height]:
            tx, pool = bundle_key(bundle)
            outputs = [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}
                       for coin in trace.contexts[height, tx]]
            same(bundle.job["previousOutputs"], outputs, f"H{height} tx{tx} {pool} causal previous-output vector")
            if block.transactions[tx].coinbase:
                coinbases.add((height, tx))
    matched = [receipt for height in PAIRED for receipt in action_receipts(originals[height - 1])]
    same(matched, [case.retained_receipt for case in selected], "independent issued Action receipts match replay inputs")
    return History(profile, originals, states, bundles, coinbases)


def coverage(history: History) -> list[dict]:
    selected = []
    for height in SELECTED:
        for bundle in history.bundles[height]:
            tx, pool = bundle_key(bundle)
            obs = bundle.observation
            selected.append({"height": height, "txIndex": tx, "pool": pool, "format": obs["format"],
                             "revision": obs["revision"], "flags": obs["flags"], "balance": obs["balance"],
                             "coinbase": (height, tx) in history.coinbases, "spendsEnabled": bool(obs["flags"] & 1),
                             "spendActions": len(obs["actions"]), "bindingSignatures": 1})
    same([(x["height"], x["txIndex"], x["pool"], x["format"], x["flags"], x["spendActions"]) for x in selected],
         [(412, 0, "orchard", 5, 2, 1), (413, 1, "orchard", 5, 3, 1), (413, 2, "orchard", 5, 3, 1),
          (415, 1, "orchard", 5, 3, 2), (420, 0, "ironwood", 6, 6, 1),
          (424, 1, "orchard", 6, 3, 2), (424, 1, "ironwood", 6, 7, 1),
          (428, 1, "ironwood", 6, 7, 1), (428, 2, "ironwood", 6, 7, 2)], "selected Action family inventory")
    zero, = [entry for entry in selected if entry["height"] == 415]
    require(zero["balance"] == 0, "H415 present zero-balance family")
    same([x["height"] for x in selected if x["coinbase"] and not x["spendsEnabled"]], [412, 420],
         "permitted coinbase signatures with spends disabled")
    return selected
