"""Independent source-history comparison with compatibility and checked observations.

Roots and frontiers use the entire original source prefix and native compression
as a primitive oracle; this is bounded integration evidence, not a proof.
"""
from functools import lru_cache
import re

from historical_capture import read_hash_map
from historical_note_tree_reference import DEPTH, EMPTY_VECTOR_LE, NativeCompression, PerfectTree, read_node
from qualification import require
from shielded_history_reference import History, POOLS, compare_inventory

FAMILY = "mixed-block-genuine-shielded-history"
CASES = {
    "shielded-history-nu63-h419": ("nu63", 419),
    "shielded-history-nu63-h420-reset": ("nu63", 420),
    "shielded-history-nu63-h422": ("nu63", 422),
    "shielded-history-nu63-h424": ("nu63", 424),
    "shielded-history-nu63-h425-continuation": ("nu63", 425),
    "shielded-history-nu7-h480-reset": ("nu7", 480),
    "shielded-history-nu7-h481": ("nu7", 481),
}

_HASH = re.compile(r"[0-9a-f]{64}")
_HEX = re.compile(r"(?:[0-9a-f]{2})+")
_CAPACITY = 1 << DEPTH
_MONEY = 2_100_000_000_000_000
_COMPONENTS = {p + suffix for p in POOLS for suffix in ("Nullifiers", "Anchors")}


def _uint(value, maximum):
    return type(value) is int and 0 <= value <= maximum


def _hex(value, pattern):
    return type(value) is str and pattern.fullmatch(value) is not None


def _pool_metadata(pool, label):
    require(type(pool) is dict and pool.keys() == {"active", "root", "frontier", "leafCount", "valueBalance"}
            and type(pool["active"]) is bool and _hex(pool["root"], _HASH) and _hex(pool["frontier"], _HEX)
            and _uint(pool["leafCount"], _CAPACITY) and _uint(pool["valueBalance"], _MONEY),
            f"{label}: malformed modern tree metadata")


def _compare_pool(expected, actual, entries, tree, stream, label):
    require(actual["active"] is expected.active, f"{label}: activation differs")
    require(all(type(row) is tuple and len(row) == 6 and
                _uint(row[0], 0xffff_ffff) and row[0] != 0 and
                all(_uint(index, 0xffff_ffff) for index in row[1:4]) and
                all(type(value) is bytes and len(value) == 32 for value in row[4:])
                for row in stream), f"{label}: malformed event coordinates or bytes")
    maps = {}
    for suffix in ("Nullifiers", "Anchors"):
        mapping = read_hash_map(entries[suffix], f"{label}.{suffix}")
        maps[suffix] = [(bytes.fromhex(key)[::-1], bytes.fromhex(value)[::-1]) for key, value in mapping.items()]
    try:
        compare_inventory(expected, nullifiers=maps["Nullifiers"],
                          commitments=[row[5] for row in stream], anchors=maps["Anchors"])
    except ValueError as error:
        raise ValueError(f"{label}: {error}") from error
    require((actual["leafCount"], actual["frontier"], actual["root"]) == (tree.count, tree.frontier, tree.root),
            f"{label}: source tree differs")
    require(stream == [(e.height, e.transaction, e.action, e.position, e.nullifier, e.cmx)
                       for e in expected.events], f"{label}: source positions differ")
    if not expected.active:
        require(actual["valueBalance"] == 0, f"{label}: dormant value balance differs")


def compare_cut(cut, snapshot, trees, streams, identity, label):
    """Compare the live probe's exact both-pool observation at one bound cut."""
    from cross_pool_mixed_evidence import _snapshot_pages

    require(type(snapshot) is dict and snapshot.keys() ==
            {"schemaVersion", "height", "tip", "profileSha256", "pools", "counts", "pages"}
            and type(snapshot["schemaVersion"]) is int and snapshot["schemaVersion"] == 2
            and _uint(snapshot["height"], 0xffff_ffff)
            and _hex(snapshot["tip"], _HASH) and _hex(snapshot["profileSha256"], _HASH),
            f"{label}: malformed modern snapshot")
    require(snapshot["height"] == cut.height == identity["height"] and snapshot["tip"] == identity["tip"]
            and snapshot["profileSha256"] == identity["profileSha256"], f"{label}: foreign snapshot generation")
    pools, counts, pages = (snapshot[key] for key in ("pools", "counts", "pages"))
    require(type(pools) is dict and pools.keys() == set(POOLS)
            and type(counts) is dict and counts.keys() == _COMPONENTS
            and all(_uint(value, _CAPACITY + 1) for value in counts.values()) and type(pages) is list,
            f"{label}: modern snapshot component inventory differs")
    entries = _snapshot_pages(counts, pages, label, page_size=256)
    for pool in POOLS:
        owner = f"{label}.{pool}"
        actual = pools[pool]
        _pool_metadata(actual, owner)
        _compare_pool(cut.pools[pool], actual, {s: entries[pool + s] for s in ("Nullifiers", "Anchors")},
                      trees[pool], streams[pool], owner)


def active_geometry(snapshot):
    """Project actual active metadata into the established note schedule consumer's shape."""
    return {pool + field: value for pool, row in snapshot["pools"].items() if row["active"]
            for field, value in (("Root", row["root"]), ("Frontier", row["frontier"]), ("LeafCount", row["leafCount"]))}

def _append_receipt_events(streams, receipts, height, label):
    owners = {11: "orchard", 15: "ironwood"}
    for receipt in receipts:
        job = receipt["job"]
        if job["kind"] not in owners:
            require("actionAuthorization" not in receipt, f"{label}: foreign verifier trace")
            continue
        pool = owners[job["kind"]]
        verified = receipt["actionAuthorization"]
        actions = verified["actions"]
        require(_uint(height, 0xffff_ffff) and height != 0 and _uint(job["txIndex"], 0xffff_ffff),
                f"{label}: malformed verifier coordinates")
        require(verified["source"] == "zebra-halo2-item-input" and verified["pool"] == pool
                and type(actions) is list and actions
                and all(type(receipt[k]) is int and receipt[k] == 1 for k in ("proofs", "bindingSignatures"))
                and type(receipt["spendSignatures"]) is int and receipt["spendSignatures"] == len(actions),
                f"{label}: missing successful owning verifier use")
        stream = streams[pool]
        for ordinal, action in enumerate(actions):
            require(_uint(action["ordinal"], 0xffff_ffff) and action["ordinal"] == ordinal
                    and _hex(action["nullifier"], _HASH) and _hex(action["cmx"], _HASH),
                    f"{label}: malformed or reordered verifier Action")
            stream.append((height, job["txIndex"], action["ordinal"], len(stream),
                           bytes.fromhex(action["nullifier"]), bytes.fromhex(action["cmx"])))


def compare_compatibility_cut(cut, frames, trees, streams, label):
    from cross_pool_mixed_evidence import _snapshot
    state, entries = _snapshot(frames, label, pool_effects=True)
    require(_uint(state.get("height"), 0xffff_ffff) and state["height"] == cut.height,
            f"{label}: foreign snapshot height")
    fields = {"root": "Root", "frontier": "Frontier", "leafCount": "LeafCount", "valueBalance": "ValueBalance"}
    for pool in POOLS:
        owner = f"{label}.{pool}"
        expected = cut.pools[pool]
        inactive = pool in state["inactiveComponents"]
        require(inactive != expected.active, f"{owner}: activation differs")
        if inactive:
            require(not expected.events and not streams[pool], f"{owner}: inactive pool has events")
            require(all(pool + suffix not in state for suffix in fields.values()),
                    f"{owner}: unexpected dormant fields in compatibility snapshot")
            continue
        actual = {"active": True, **{key: state.get(pool + suffix) for key, suffix in fields.items()}}
        _pool_metadata(actual, owner)
        _compare_pool(expected, actual, {s: entries[pool + s] for s in ("Nullifiers", "Anchors")},
                      trees[pool], streams[pool], owner)


def compare_continuation(rows, before, replacement, successor, label):
    from mixed_block_context import IDS, _assert_continuation_session, _strict_equal

    _assert_continuation_session(rows, tuple(IDS[name] for name in ("v6_poison", "v6_healthy", "v6_followup")))
    poison, healthy, following = rows
    require("next" not in poison and "nextSnapshot" not in poison,
            f"{label}: refusal published a candidate")
    for got, want, role in (
        (poison.get("beforeSnapshot"), before, "refused"),
        (healthy.get("beforeSnapshot"), before, "retry-parent"),
        (healthy.get("nextSnapshot"), replacement, "retry-installed"),
        (following.get("beforeSnapshot"), replacement, "continuation-parent"),
        (following.get("nextSnapshot"), successor, "continuation-installed"),
    ):
        _strict_equal(got, want, f"{label}.{role}")


def evidence(root, output, arguments, stages, continuation_launch):
    from mixed_block_context import IDS, _dump, _raw, _rows, _snapshot_frames
    from observations import identity
    from orchard_action_reference import match_receipts, read_block
    from utxo_provenance_reference import replay_original
    cases, artifacts = [], []
    continuation_id = "shielded-history-nu63-h425-continuation"
    require(continuation_launch["id"] == IDS["v6_continuation"], "foreign continuation launch")
    continuation_log = output / f"{IDS['v6_continuation']}.stdout.log"
    require(identity(continuation_log) == continuation_launch["stdout"], "foreign continuation response")
    continuation = _rows(continuation_log, continuation_id)
    nu63 = stages["nu63"]
    compare_continuation(continuation, *(_snapshot_frames(nu63, h, continuation_id)
                                        for h in (423, 424, 425)), continuation_id)
    with NativeCompression(arguments.note_tree_backend) as native:
        compress = lru_cache(maxsize=None)(native)
        @lru_cache(maxsize=None)
        def tree(commitments):
            return PerfectTree([read_node(value) for value in commitments], compress).observe()
        def root_for(pool, commitments):
            return bytes.fromhex(tree(commitments).root)[::-1]
        initial = bytes.fromhex(EMPTY_VECTOR_LE[DEPTH])
        for lane, stage in stages.items():
            selected = {height: identifier for identifier, (name, height) in CASES.items() if name == lane}
            history = History(stage.profile, root_name="perfect-tree-native-compression",
                              root=root_for, initial_roots={pool: initial for pool in POOLS})
            profile_bytes = (root / "profiles" / (stage.lane + ".json")).read_bytes()
            consensus = stage.profile["consensus"]
            trace = replay_original((_raw(stage.corpus, stage.index[h], f"{lane} source H{h}")
                                     for h in range(max(selected) + 1)),
                                    genesis=bytes.fromhex(consensus["genesis"]["rawHex"]),
                                    maturity=consensus["subsidy"]["coinbaseMaturity"],
                                    max_money=consensus["subsidy"]["maxMoney"])
            streams = {pool: [] for pool in POOLS}
            for height in range(1, max(selected) + 1):
                block = trace.blocks[height]
                raw = block.raw
                require(raw is not None, f"{lane} H{height}: original bytes missing from source replay")
                cut = history.append(raw)
                receipts = stage.transitions[height][3]["receipts"]
                _append_receipt_events(streams, receipts, height, f"{lane} H{height}")
                if height not in selected:
                    continue
                identifier = selected[height]
                frames = _snapshot_frames(stage, height, identifier)
                previous = {ordinal: [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}
                                      for coin in trace.contexts[height, ordinal]]
                            for ordinal in range(len(block.transactions))}
                actions = read_block(raw, profile_bytes=profile_bytes, height=height, previous_outputs=previous)
                match_receipts(actions, receipts)
                observations = {pool: tree(cut.pools[pool].commitments) for pool in POOLS}
                if lane == "nu63" and height in (424, 425):
                    require(all(cut.pools[pool].events for pool in POOLS),
                            f"{identifier}: both pools must have genuine prior events")
                compare_compatibility_cut(cut, frames, observations, streams, identifier)
                payload = {"id": identifier, "profile": stage.manifest["profileId"],
                           "height": height, "sourcePrefix": [stage.index[n] for n in range(1, height + 1)],
                           "snapshotReceipt": stage.snapshots[height],
                           "dormantWire": "inactive modern components are omitted, not read back",
                           "actionVerificationReceipts": [row for row in receipts if row["job"]["kind"] in (11, 15)],
                           "pools": {pool: {"active": cut.pools[pool].active,
                               "root": observations[pool].root, "frontier": observations[pool].frontier,
                               "count": observations[pool].count,
                               "nullifierKeysLE": [key.hex() for key in cut.pools[pool].nullifiers],
                               "anchorKeysLE": [key.hex() for key in cut.pools[pool].anchors],
                               "events": [{"height": event.height, "transaction": event.transaction,
                                   "action": event.action, "position": event.position,
                                   "nullifierLE": event.nullifier.hex(), "cmxLE": event.cmx.hex(),
                                   "transactionSpan": event.transaction_span, "actionSpan": event.action_span}
                                   for event in cut.pools[pool].events]}
                               for pool in POOLS},
                           "orderedVerifierEvents": {pool: [
                               [h, tx, ordinal, position, nf.hex(), cmx.hex()]
                               for h, tx, ordinal, position, nf, cmx in streams[pool]]
                               for pool in POOLS},
                           "limitations": ["native compression is a primitive interpretation, not a cryptographic proof"]}
                if identifier == continuation_id:
                    payload["liveContinuation"] = continuation_launch["stdout"]
                    payload["liveReceiptBoundaries"] = continuation_launch["receiptBoundaries"]
                path = output / (identifier + ".json")
                _dump(path, payload)
                artifact = identity(path)
                artifacts.append(artifact)
                cases.append({"id": identifier, "height": height, "scope": "genuine-source-history-snapshot",
                              "status": "passed", "executions": 1, "artifact": artifact})
        trace_path = output / "shielded-history-compression.json"
        _dump(trace_path, {"backend": identity(arguments.note_tree_backend, executable=True),
                           "evaluations": [{"request": row.request, "result": row.result} for row in native.trace]})
        artifacts.append(identity(trace_path))
    return cases, artifacts
