"""Genuine source-history comparison against retained checked snapshots.

Roots and frontiers use the entire original source prefix and native compression
as a primitive oracle; this is bounded integration evidence, not a proof.
"""
from functools import lru_cache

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
        require(verified["source"] == "zebra-halo2-item-input" and verified["pool"] == pool
                and actions and receipt["proofs"] == receipt["bindingSignatures"] == 1
                and receipt["spendSignatures"] == len(actions),
                f"{label}: missing successful owning verifier use")
        stream = streams[pool]
        for action in actions:
            stream.append((height, job["txIndex"], action["ordinal"], len(stream),
                           bytes.fromhex(action["nullifier"]), bytes.fromhex(action["cmx"])))


def compare_cut(cut, frames, trees, streams, label):
    from cross_pool_mixed_evidence import _snapshot
    state, entries = _snapshot(frames, label, pool_effects=True)
    require(state.get("height") == cut.height, f"{label}: foreign snapshot height")
    for pool in POOLS:
        expected = cut.pools[pool]
        stream = streams[pool]
        inactive = pool in state["inactiveComponents"]
        require(inactive != expected.active, f"{label}: {pool} activation differs")
        if inactive:
            require(not expected.events and not stream, f"{label}: inactive {pool} has events")
            continue
        rows = {}
        for suffix in ("Nullifiers", "Anchors"):
            mapping = read_hash_map(entries[pool + suffix], f"{label}.{pool}{suffix}")
            rows[suffix] = [(bytes.fromhex(key)[::-1], bytes.fromhex(value)[::-1])
                            for key, value in mapping.items()]
        try:
            compare_inventory(expected, nullifiers=rows["Nullifiers"],
                              commitments=[row[5] for row in stream], anchors=rows["Anchors"])
        except ValueError as error:
            raise ValueError(f"{label}: {pool}: {error}") from error
        tree = trees[pool]
        require((state[pool + "LeafCount"], state[pool + "Frontier"], state[pool + "Root"]) ==
                (tree.count, tree.frontier, tree.root), f"{label}: {pool} source tree differs")
        require(stream == [(event.height, event.transaction, event.action, event.position,
                            event.nullifier, event.cmx) for event in expected.events],
                f"{label}: {pool} source positions differ")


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
                compare_cut(cut, frames, observations, streams, identifier)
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
