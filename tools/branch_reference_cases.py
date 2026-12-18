"""Deterministic supplied-state controls for branch_reference, not checked history."""
from copy import deepcopy
import random

import branch_reference as r
import utxo_provenance_reference as transparent


def _hash(n):
    return f"{n:064x}"


def supplied(seed=719):
    """Four independently constructed cuts plus an alternative, with finite maps.

    Synthetic fields and identities do not assert valid blocks or native proofs.
    Equal root bytes are deliberately shared across pool namespaces.
    """
    rng = random.Random(seed)
    common, fork, alt = (_hash(rng.randrange(1, 1 << 128)) for _ in range(3))
    profile = {"profileId": "supplied", "profileSha256": _hash(20),
               "consensus": {"activations": {"sapling": 3, "nu5": 4, "nu6_3": 5, "nu7": 6},
                             "pow": {"averagingWindow": 2}, "nu7": {"initialNsmValueBalance": 17}},
               "zebraCompatible": False}
    coin = {"hash": _hash(90), "index": 2, "value": 11, "scriptPubKey": "51",
            "originHeight": 1, "coinbase": True, "originVersion": 4}
    maps = {name: [[common, common]] for name in r.MAPS if name not in ("utxos", "prefix", "sproutAnchors")}
    maps["utxos"] = [[[coin["hash"], 2], coin]]
    maps["sproutAnchors"] = [[common, {"root": common, "frontier": "0000", "leafCount": 0}]]
    maps["prefix"] = [[0, {"height": 0, "blockHash": _hash(1), "rawSha256": _hash(2)}]]
    base = {"profile": profile, "saplingActive": False, "nsmRaw": 0, "maps": maps, "headerWork": [16, 17],
            "snapshot": [{"outcome": "snapshot_begin", "state": {
                "height": 2, "tip": _hash(2), "chainWork": "33", "era": "sprout",
                "history": None, "sproutRoot": common, "sproutFrontier": "0000", "sproutLeafCount": 0,
                "saplingRoot": common, "saplingFrontier": "0000", "saplingLeafCount": 0,
                "transparentValueBalance": 11, "sproutValueBalance": 7, "saplingValueBalance": 2,
                "deferredValueBalance": 3, "nsmValueBalance": 0}},
                {"outcome": "snapshot_page", "component": "headers", "ordinal": 0,
                 "entries": [{"hash": _hash(1), "time": 10, "nBits": 11},
                             {"hash": _hash(2), "time": 20, "nBits": 12}]},
                {"outcome": "snapshot_end", "counts": {"headers": 2}}],
            "modern": {"pools": {pool: {"active": False, "root": common, "frontier": "0000",
                                               "leafCount": 0, "valueBalance": 0}
                                    for pool in ("orchard", "ironwood")}, "pages": [], "counts": {}}}
    cuts = [base]
    for i in range(1, 4):
        state = deepcopy(cuts[-1])
        meta = state["snapshot"][0]["state"]
        meta.update(height=2+i, tip=_hash(2+i), chainWork=str(33+i*7),
                    era=("sapling", "nu5", "nu6_3")[i-1],
                    history={"branchId": i, "leafCount": i, "nodeCount": i*2-1,
                             "root": common, "format": i, "peaks": [{"index": i, "entry": f"{i:02x}"}]},
                    sproutFrontier=f"{i:04x}", sproutLeafCount=i,
                    saplingFrontier=f"{i+1:04x}", saplingLeafCount=i,
                    transparentValueBalance=11+i, sproutValueBalance=7+i,
                    saplingValueBalance=2+i, deferredValueBalance=3+i)
        state["saplingActive"] = True
        state["nsmRaw"] = i * 5
        meta["nsmValueBalance"] = 17 if i == 3 else state["nsmRaw"]
        state["snapshot"][1]["entries"] = [{"hash": _hash(i+1), "time": 20+i, "nBits": 12+i},
                                            {"hash": _hash(i+2), "time": 30+i, "nBits": 13+i}]
        state["modern"]["pools"]["orchard"].update(active=i >= 2, frontier=f"{i:04x}", leafCount=i,
                                                     valueBalance=i*3)
        state["modern"]["pools"]["ironwood"].update(active=i >= 3, frontier=f"{i+3:04x}", leafCount=i,
                                                      valueBalance=i*4)
        state["maps"]["sproutAnchors"][0][1] = {"root": common, "frontier": f"{i:04x}", "leafCount": i}
        state["maps"]["utxos"][0][1]["value"] += i
        state["maps"]["utxos"][0][1]["scriptPubKey"] += "51"
        state["maps"]["utxos"][0][1]["originVersion"] = 4+i
        state["maps"]["prefix"].append([i, {"height": i, "blockHash": _hash(i+2), "rawSha256": _hash(50+i)}])
        for name in r.MAPS:
            if name not in ("utxos", "prefix", "sproutAnchors"):
                state["maps"][name].append([_hash(100+i), _hash(200+i)])
        cuts.append(state)
    # The discarded-only nullifier is also reused on the alternative; equal
    # bytes in other namespaces are independent entries, never a global set.
    cuts[3]["maps"]["saplingNullifiers"].append([fork, fork])
    replacement = deepcopy(cuts[1])
    replacement["snapshot"][0]["state"].update(height=4, tip=alt, chainWork="89", era="nu5")
    replacement["maps"]["saplingNullifiers"].append([fork, fork])
    replacement["maps"]["orchardNullifiers"].append([fork, common])
    replacement["maps"]["prefix"].append([2, {"height": 2, "blockHash": alt, "rawSha256": _hash(777)}])
    return cuts, replacement


def _must_fail(call, exception):
    try:
        call()
    except exception:
        return
    raise AssertionError(f"expected {exception.__name__}")


def _transparent_controls():
    t = transparent
    def tx(n, inputs, outputs, version=4):
        return t.Transaction(_hash(n), version, "supplied", tuple(inputs), tuple(outputs), (0, 0))
    def cb(n, outputs):
        return tx(n, [t.NULL], outputs)
    genesis = t.Block(_hash(1), _hash(0), _hash(11), (cb(10, [(0, b"")]),))
    h1 = t.Block(_hash(2), _hash(1), _hash(12), (cb(20, [(1, b"\x6a"), (7, b"\x51"), (8, b"\x52")]),))
    immature = t.Block(_hash(3), _hash(2), _hash(13), (cb(30, []), tx(31, [(_hash(20), 1)], [(7, b"\x51")])))
    _must_fail(lambda: t.replay_component([genesis, h1, immature], genesis=genesis, maturity=2, max_money=100), t.Refusal)
    h2 = t.Block(_hash(3), _hash(2), _hash(13), (cb(30, []),))
    h3 = t.Block(_hash(4), _hash(3), _hash(14), (cb(40, []),
        tx(41, [(_hash(20), 1)], [(1, b"\x6a"), (6, b"\x51")]),
        tx(42, [(_hash(41), 1)], [(6, b"\x53")], version=5)))
    trace = t.replay_component([genesis, h1, h2, h3], genesis=genesis, maturity=2, max_money=100)
    points = {coin.point: coin for coin in trace.boundary(3)}
    assert set(points) == {(_hash(20), 2), (_hash(42), 0)}
    assert points[_hash(20), 2].coinbase and points[_hash(42), 0].origin_version == 5
    assert trace.contexts[3, 2][0].point == (_hash(41), 1)
    assert (_hash(41), 0) in trace.key_universe(3)


def _epoch_controls():
    # Supplied boundary observations distinguish the entire old history on an
    # epoch reset, not just its root; the same pool root is deliberately reused.
    for activation, name in ((3, "sapling"), (4, "nu5"), (5, "nu6_3"), (6, "nu7")):
        base, _ = supplied(activation)
        cuts = []
        for height in (activation - 1, activation, activation + 1):
            state = deepcopy(base[0])
            meta = state["snapshot"][0]["state"]
            era = "before" if height < activation else name
            meta.update(height=height, era=era, chainWork=str(height * 11),
                        history={"branchId": activation if height >= activation else activation - 1,
                                 "format": name if height >= activation else "old",
                                 "leafCount": height, "nodeCount": height * 2 - 1,
                                 "root": meta["sproutRoot"],
                                 "peaks": [{"index": height, "entry": f"{height:04x}"}]})
            state["saplingActive"] = height >= 3
            state["modern"]["pools"]["orchard"]["active"] = height >= 4
            state["modern"]["pools"]["ironwood"]["active"] = height >= 5
            state["nsmRaw"] = 17 if height >= 6 else 0
            meta["nsmValueBalance"] = 17 if height >= 5 else 0
            state["snapshot"][1]["entries"] = [
                {"hash": _hash(height), "time": height * 10, "nBits": height + 1}]
            cuts.append(state)
        model = r.Reference(cuts[0])
        one = model.advance(cuts[1])
        two = model.advance(cuts[2])
        model.detach([two, one])
        model.compare(cuts[0])
        if name == "nu7":
            assert cuts[0]["nsmRaw"] == 0
            assert cuts[0]["snapshot"][0]["state"]["nsmValueBalance"] == 17
            assert cuts[1]["nsmRaw"] == 17


def check():
    """Return a labeled result only after all supplied component controls pass."""
    for seed in (7, 719, 20261218):
        cuts, replacement = supplied(seed)
        ref = r.Reference(cuts[0])
        first = ref.advance(cuts[1])
        second = ref.advance(cuts[2])
        third = ref.advance(cuts[3])
        token = ref.prepare()
        ref.detach([third, second])
        ref.compare(cuts[1])
        discarded = cuts[3]["maps"]["saplingNullifiers"][-1][0]
        assert all(key != discarded for key, _ in ref.state["maps"]["saplingNullifiers"])
        second2, third2 = ref.switch([], [cuts[2], cuts[3]])
        ref.compare(cuts[3])
        _must_fail(lambda: ref.resume(token, replacement), r.Stale)
        ids = ref.switch([third2, second2], [replacement])
        ref.compare(replacement)
        assert any(key == discarded for key, _ in ref.state["maps"]["saplingNullifiers"])
        before, generation = ref.state, ref.generation
        _must_fail(lambda: ref.detach([third2]), r.Refusal)
        assert ref.state == before and ref.generation == generation + 1
        _must_fail(lambda: ref.detach([first, ids[0]]), r.Refusal)
        ref.compare(replacement)
        ref.detach(ids)
        ref.compare(cuts[1])
        # Every namespace includes a value mutation with the same keys/count.
        for name in r.MAPS:
            wrong = deepcopy(cuts[1])
            wrong["maps"][name][0][1] = {"suppliedWrongValue": name}
            _must_fail(lambda wrong=wrong: ref.compare(wrong), AssertionError)
        mutations = [
            (("saplingActive",), False), (("nsmRaw",), -1),
            (("profile", "consensus", "pow", "averagingWindow"), 99),
            (("snapshot", 0, "state", "height"), 999),
            (("snapshot", 0, "state", "tip"), _hash(999)),
            (("snapshot", 0, "state", "chainWork"), "0"),
            (("snapshot", 0, "state", "sproutRoot"), _hash(999)),
            (("snapshot", 0, "state", "sproutFrontier"), "ffff"),
            (("snapshot", 0, "state", "sproutLeafCount"), 999),
            (("snapshot", 0, "state", "saplingRoot"), _hash(999)),
            (("snapshot", 0, "state", "saplingFrontier"), "ffff"),
            (("snapshot", 0, "state", "saplingLeafCount"), 999),
            (("snapshot", 0, "state", "transparentValueBalance"), -1),
            (("snapshot", 0, "state", "sproutValueBalance"), -1),
            (("snapshot", 0, "state", "saplingValueBalance"), -1),
            (("snapshot", 0, "state", "deferredValueBalance"), -1),
            (("snapshot", 0, "state", "nsmValueBalance"), -1),
            (("snapshot", 0, "state", "history", "branchId"), 999),
            (("snapshot", 0, "state", "history", "format"), 999),
            (("snapshot", 0, "state", "history", "leafCount"), 999),
            (("snapshot", 0, "state", "history", "nodeCount"), 999),
            (("snapshot", 0, "state", "history", "peaks", 0, "entry"), "ffff"),
            (("headerWork", 0), 999),
            (("snapshot", 1, "entries", 0, "time"), 999),
            (("snapshot", 1, "entries", 0, "nBits"), 999),
        ]
        for pool in ("orchard", "ironwood"):
            for field, value in (("active", True), ("root", _hash(999)), ("frontier", "ffff"),
                                 ("leafCount", 999), ("valueBalance", -1)):
                mutations.append((("modern", "pools", pool, field), value))
        for path, value in mutations:
            wrong = deepcopy(cuts[1])
            target = wrong
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = value
            _must_fail(lambda wrong=wrong: ref.compare(wrong), AssertionError)
        # A failed speculative replacement after a valid first cut must not publish it.
        bad = deepcopy(cuts[3]); bad["profile"]["profileId"] = "foreign"
        before = ref.state
        _must_fail(lambda: ref.switch([], [cuts[2], bad]), r.Refusal)
        assert ref.state == before
        ref.advance(cuts[2]); ref.compare(cuts[2])
        # Receipt/capability failures retire the operation but not the branch.
        prior = ref.state
        ref.fail()
        ref.compare(prior)
        ref.advance(cuts[3])
        ref.compare(cuts[3])
    _transparent_controls()
    _epoch_controls()
    return {"scope": "supplied-state-only", "seeds": [7, 719, 20261218],
            "families": ["inverse-and-atomic-switch", "all-map-values", "transparent-occurrences",
                         "anchors-and-nullifier-namespaces", "activation-epochs-reserve",
                         "headers-profile-accounting", "failure-and-aba"]}
