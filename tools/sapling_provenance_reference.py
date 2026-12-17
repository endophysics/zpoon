"""Original-byte Sapling inventory and finite fixed-compression history audit.

This is an evidence-side model, not an ancestry checker or a Pedersen proof.
Compression answers are observed primitive results, globally constrained to one
function; interval-tree evaluation and all inventories are independently built
from the original serialized blocks, never from an actor tree or map.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path

from historical_v5_bytes import _strict_equal
from sapling_tree_reference import PerfectTree, read_node, raw_node, compression_message, DOMAIN
from sapling_tree_component import audit_trace
from v4_cases import _parse_v4_transaction
from v5_cases import parse_v5
from v6_reference import _block

CASES = ("genesis", "dormant", "activation", "v4-output", "v5-output",
         "v6-output", "v4-spend", "v6-spend", "coinbase-output",
         "output-only", "empty-append", "frontier-carry", "epoch-reset",
         "failure-continuation", "h301-v4-spend", "h412-v5-output",
         "h420-epoch", "h425-v6-output", "h429-v6-spend")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def lines(path):
    with Path(path).open(encoding="utf-8") as source:
        for line in source:
            require(bool(line.strip()), f"empty record in {path}")
            yield json.loads(line)


def _wire(raw, span):
    a, b = span
    require(0 <= a < b <= len(raw) and b - a == 32, "source field span")
    return raw[a:b].hex()


def source_events(raw, height, parent_count=0):
    """Return ordered original Spend/Output occurrences and signed pool delta."""
    block, stop = _block(raw, 0, len(raw))
    require(stop == len(raw), "source trailing bytes")
    spends, outputs, delta, transactions = [], [], 0, []
    for tx in block["transactions"]:
        version, (start, end) = tx["classification"], tx["location"]
        if version == "v4":
            view = _parse_v4_transaction(raw, start)
            require(view["stop"] == end, "V4 transaction extent")
            spans = view["spans"]
            ss = [(x["fields"]["nullifier"], x["fields"]["anchor"], x["span"]) for x in spans["spendSpans"]]
            os = [(x["fields"]["cmu"], x["span"]) for x in spans["saplingOutputSpans"]]
            balance = view["rawSapling"]["saplingBalance"]
        elif version in ("v5", "v6"):
            view = parse_v5(raw, start, end) if version == "v5" else tx["v6"]
            component = view["sapling"]
            anchor = component["sharedAnchor"]
            ss = [(x["nullifier"]["location"], anchor["location"], x["location"]) for x in component["spends"]]
            os = [(x["cmu"]["location"], x["location"]) for x in component["outputs"]]
            field = component["valueBalance"]
            balance = field["value"] if field is not None else 0
        else:
            ss, os, balance = [], [], 0
        transactions.append(dict(version=int(version[1:]), saplingBalance=balance,
                                 saplingSpends=[dict(anchor=bytes.fromhex(_wire(raw, anchor))[::-1].hex(),
                                                    nullifier=bytes.fromhex(_wire(raw, nf))[::-1].hex())
                                                for nf, anchor, _ in ss],
                                 saplingCommitments=[bytes.fromhex(_wire(raw, cmu))[::-1].hex() for cmu, _ in os]))
        delta -= balance
        common = {"height": height, "transaction": tx["index"], "transactionSpan": [start, end],
                  "format": int(version[1:]), "pool": "sapling"}
        for ordinal, (nf, anchor, span) in enumerate(ss):
            spends.append({**common, "spend": ordinal, "span": span,
                           "nullifierSpan": nf, "anchorSpan": anchor,
                           "nullifier": bytes.fromhex(_wire(raw, nf))[::-1].hex(),
                           "anchor": bytes.fromhex(_wire(raw, anchor))[::-1].hex()})
        for ordinal, (cmu, span) in enumerate(os):
            wire = _wire(raw, cmu)
            read_node(bytes.fromhex(wire))
            outputs.append({**common, "output": ordinal, "span": span, "cmuSpan": cmu,
                            "cmu": wire, "position": parent_count + len(outputs)})
    return spends, outputs, delta, transactions, block["header"]["location"]


def check_projection(observed, expected):
    require(len(observed) == len(expected), "original transaction count")
    for tx, original in zip(observed, expected, strict=True):
        for key, value in original.items():
            _strict_equal(tx[key], value, "original." + key)


def check_spends(spends, anchors, nullifiers):
    """Parent anchors and current insertion cut; returns all prior origins."""
    known = set(nullifiers)
    results = []
    for event in spends:
        origins = [r["height"] for r in anchors if r["root"] == event["anchor"]]
        require(bool(origins), "unknown parent anchor")
        require(event["nullifier"] not in known, "duplicate nullifier")
        results.append({**event, "anchorOrigins": origins, "insertionCut": sorted(known)})
        known.add(event["nullifier"])
    return results


def compare_map(rows, keys, label):
    wanted = [[key, key] for key in sorted(keys)]
    require(rows == wanted, f"{label} exact ordered map")


def check_state(state, cut):
    require(state["saplingTree"] == cut["tree"] and type(state["saplingTree"]["active"]) is bool and
            type(state["saplingTree"]["leafCount"]) is int, "tree differs from original interval history")
    require(type(state["saplingValueBalance"]) is int and
            state["saplingValueBalance"] == cut["valueBalance"], "Sapling balance differs")
    compare_map(state["saplingAnchors"], {r["root"] for r in cut["registrations"]}, "anchors")
    compare_map(state["saplingNullifiers"], {s["nullifier"] for s in cut["spends"]}, "nullifiers")


def record_primitive(answers, level, left, right, result):
    read_node(bytes.fromhex(result))
    key = (level, left, right)
    require(key not in answers or answers[key] == result, "Pedersen answer drift")
    answers[key] = result


def _primitives(path):
    answers = {}
    for row in lines(path):
        for step in row.get("saplingTreeTrace", []):
            q = step["request"]
            replies = step["replies"]
            require(len(replies) == 1 and replies[0]["request"] == q, "primitive association")
            left, right = read_node(bytes.fromhex(q["left"])), read_node(bytes.fromhex(q["right"]))
            level = q["level"]
            require(q["domain"] == DOMAIN and q["message"] == compression_message(level, left, right).hex(),
                    "primitive input encoding")
            result = replies[0]["result"]
            record_primitive(answers, level, left, right, result)
    return answers


def audit(output: Path, profile_bytes: bytes):
    output = Path(output)
    profile = json.loads(profile_bytes)
    genesis = profile["consensus"]["genesis"]
    activation = profile["consensus"]["activations"]["sapling"]
    init_iter = lines(output / "initialize.jsonl")
    init = next(init_iter)
    require(next(init_iter, None) is None, "initialization cardinality")
    require(init["profileSha256"] == sha256(profile_bytes).hexdigest() and
            init["profileId"] == profile["profileId"] and
            init["block"]["rawSha256"] == genesis["rawSha256"], "profile or genesis identity")
    answers = _primitives(output / "provenance.stdout.log")
    def compress(level, left, right):
        key = (level, left, right)
        require(key in answers, "missing fixed Pedersen answer")
        return read_node(bytes.fromhex(answers[key]))
    tree = PerfectTree([], compress).observe().as_dict()
    require(tree["root"] == genesis["emptySaplingRoot"] and tree["frontier"] == genesis["emptySaplingFrontier"],
            "initial root agreement")
    current = {"height": 0, "blockHash": genesis["blockHash"], "sourceSha256": genesis["rawSha256"],
               "tree": {"active": False, "root": tree["root"], "frontier": tree["frontier"], "leafCount": 0},
               "valueBalance": 0, "spends": [], "outputs": [],
               "registrations": [{"height": 0, "root": tree["root"], "count": 0}]}
    frames = lines(output / "provenance.stdout.log")
    first = next(frames)
    require(first["installed"]["height"] == 0 and
            first["installed"]["tip"] == genesis["blockHash"] and
            first["installed"]["profile"] == profile["profileId"] and
            first["installed"]["profileSha256"] == sha256(profile_bytes).hexdigest(), "genesis state identity")
    check_state(first["installed"], current)
    cuts = [current]
    cases = {"genesis": {"height": 0}}
    failed = False
    failed_raw = None
    for ordinal, (attempt, row) in enumerate(zip(lines(output / "attempts.jsonl"), frames, strict=True), 1):
        req = attempt["request"]
        require(row["request"] == req and row["receivedAt"] == attempt["receivedAt"], "attempt association")
        check_state(row["before"], current)
        height = current["height"] + 1
        raw = bytes.fromhex(req["sourceHex"])
        require(req["job"] == ordinal and req["start"] == 0 and req["limit"] == len(raw),
                "attempt source bounds")
        spends, outputs, delta, expected, (header_start, header_end) = source_events(raw, height, len(current["outputs"]))
        selected = check_spends(spends, current["registrations"], [s["nullifier"] for s in current["spends"]])
        parent = current["tree"]
        candidate = sha256(sha256(raw[header_start:header_end]).digest()).digest()[::-1].hex()
        require(row["before"]["height"] == current["height"] and
                row["before"]["tip"] == current["blockHash"], "parent identity")
        context = {"candidate": candidate, "parent": row["before"]["tip"], "rawSha256": sha256(raw).hexdigest()}
        computed = audit_trace({"initialRoot": genesis["emptySaplingRoot"], "parentRoot": parent["root"],
            "parentCount": parent["leafCount"], "parentFrontier": parent["frontier"],
            "leaves": [o["cmu"] for o in outputs]}, row["saplingTreeTrace"], ordinal, context=context)
        if row["status"] != "ok":
            require(height == 425 and not failed and row.get("retained") is True and
                    (row.get("kind"), row.get("code")) == ("sapling-tree", "receipt-disagreement"),
                    "unexpected failed candidate")
            _strict_equal(row["installed"], row["before"], "failed candidate changed state")
            failed, failed_raw = True, raw
            continue
        if failed_raw is not None:
            require(height == 425 and raw == failed_raw, "failed candidate continuation source")
            failed_raw = None
        check_projection(row["block"]["transactions"], expected)
        all_outputs = current["outputs"] + outputs
        independent = PerfectTree([read_node(bytes.fromhex(o["cmu"])) for o in all_outputs], compress).observe().as_dict()
        require(computed == independent, "interval and staged tree disagree")
        tree = {"active": activation is not None and height >= activation, "root": independent["root"],
                "frontier": independent["frontier"], "leafCount": independent["count"]}
        current = {"height": height, "blockHash": candidate, "sourceSha256": sha256(raw).hexdigest(),
                   "tree": tree, "valueBalance": current["valueBalance"] + delta,
                   "spends": current["spends"] + selected, "outputs": all_outputs,
                   "registrations": current["registrations"] + [{"height": height, "root": tree["root"], "count": len(all_outputs)}]}
        require(row["installed"]["height"] == height and row["installed"]["tip"] == candidate,
                "installed source identity")
        check_state(row["installed"], current)
        cuts.append(current)
        def mark(name, **details):
            cases.setdefault(name, {"height": height, **details})
        if height < activation: mark("dormant")
        if height == activation:
            require(not outputs and not spends and tree["leafCount"] == 0, "activation not empty")
            mark("activation")
        for event in outputs:
            mark(f"v{event['format']}-output", occurrence=event)
            if event["transaction"] == 0: mark("coinbase-output", occurrence=event)
            if not any(s["transaction"] == event["transaction"] for s in spends): mark("output-only", occurrence=event)
        for event in selected: mark(f"v{event['format']}-spend", occurrence=event)
        if not outputs: mark("empty-append")
        carries = [s["request"] for s in row["saplingTreeTrace"] if s["request"]["phase"] == "append"]
        if carries:
            mark("frontier-carry", parentCount=parent["leafCount"], position=carries[0]["position"])
        if row.get("historyReset") and parent["leafCount"]:
            mark("epoch-reset", beforeCount=parent["leafCount"], afterCount=tree["leafCount"])
        if height in (301, 429):
            fmt = 4 if height == 301 else 6
            matching = [s for s in selected if s["format"] == fmt]
            require(bool(matching), f"H{height} original spend missing")
            mark(f"h{height}-v{fmt}-spend", occurrence=matching[0])
        if height in (412, 425):
            fmt = 5 if height == 412 else 6
            matching = [o for o in outputs if o["format"] == fmt]
            require(bool(matching), f"H{height} original output missing")
            mark(f"h{height}-v{fmt}-output", occurrences=matching)
        if height == 420:
            require(row.get("historyReset") and parent["leafCount"] > 0 and not outputs and
                    tree == parent, "H420 nonempty epoch preservation")
            mark("h420-epoch", count=tree["leafCount"])
        if failed and height == 425: mark("failure-continuation")
    require(current["height"] == 429 and failed and failed_raw is None, "incomplete history or failed continuation")
    require(set(cases) == set(CASES), "required original cases missing")
    return {"cases": cases, "cuts": cuts, "primitiveAnswers": [
        {"level": k[0], "left": raw_node(k[1]).hex(), "right": raw_node(k[2]).hex(), "result": v}
        for k, v in sorted(answers.items())], "profileSha256": sha256(profile_bytes).hexdigest(),
        "scope": "historical V1-V6; finite observed Pedersen interpretation, not cryptographic proof"}
