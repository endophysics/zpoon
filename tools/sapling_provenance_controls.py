"""Separating source/history model controls; these are not consensus verdicts."""
from copy import deepcopy

from sapling_provenance_reference import (check_projection, check_spends, check_state, lines, record_primitive,
                                           require, source_events)

CASES = ("positive-exact-state", "nullifier-wrong-value", "nullifier-extra", "nullifier-missing",
         "zero-value-spend", "duplicate-nullifier", "old-anchor-current-nullifiers",
         "candidate-root-not-parent-anchor", "v4-anchor-substitution", "shared-anchor-substitution",
         "output-reordered", "output-deduplicated", "spend-indexed-output", "anchor-extra",
         "anchor-missing", "anchor-wrong-value", "false-unique-origin", "pool-substitution",
         "activation-fabrication", "epoch-reset-inventory", "epoch-reset-balance",
         "failure-retains-state", "pedersen-answer-drift", "candidate-prefix-cut")


def _state(cut):
    return {"saplingTree": deepcopy(cut["tree"]), "saplingValueBalance": cut["valueBalance"],
            "saplingAnchors": [[k, k] for k in sorted({r["root"] for r in cut["registrations"]})],
            "saplingNullifiers": [[k, k] for k in sorted({s["nullifier"] for s in cut["spends"]})]}


def _output_positions(events, values):
    require(len(events) == len(values), "output cardinality")
    for pos, (event, value) in enumerate(zip(events, values, strict=True)):
        require(event["pool"] == "sapling", "wrong pool")
        require(event["position"] == pos and event["cmu"] == value, "original output position")


def exercise(output, reference):
    """Check isolated positive and negative mutations against frozen original cuts.

    Synthetic changes are model-only, not edits to actor inputs or hidden notes.
    Returned classifications identify the actual check which detected each fault.
    """
    cuts = reference["cuts"]
    by_height = {c["height"]: c for c in cuts}
    final = cuts[-1]
    result = {}

    def positive(case, fn):
        fn()
        result[case] = {"classification": "positive", "stage": "model"}

    def negative(case, fn, reason):
        try:
            fn()
        except ValueError as exc:
            require(str(exc) == reason, f"{case}: wrong failure stage: {exc}")
            result[case] = {"classification": "model-detection", "reason": reason}
        else:
            raise ValueError(f"{case}: mutation survived")

    positive("positive-exact-state", lambda: check_state(_state(final), final))
    for case, field, mutation, reason in (
        ("nullifier-wrong-value", "saplingNullifiers", lambda x: x[0].__setitem__(1, "00" * 32), "nullifiers exact ordered map"),
        ("nullifier-extra", "saplingNullifiers", lambda x: x.append(["ff" * 32] * 2), "nullifiers exact ordered map"),
        ("nullifier-missing", "saplingNullifiers", lambda x: x.pop(), "nullifiers exact ordered map"),
        ("anchor-extra", "saplingAnchors", lambda x: x.append(["ff" * 32] * 2), "anchors exact ordered map"),
        ("anchor-missing", "saplingAnchors", lambda x: x.pop(), "anchors exact ordered map"),
        ("anchor-wrong-value", "saplingAnchors", lambda x: x[0].__setitem__(1, "00" * 32), "anchors exact ordered map"),
    ):
        state = _state(final)
        mutation(state[field])
        negative(case, lambda state=state: check_state(state, final), reason)

    # The latest genuine Spend is fresh at the actual parent.
    event = deepcopy(final["spends"][-1])
    prior = by_height[event["height"] - 1]
    fresh = {k: v for k, v in event.items() if k not in ("anchorOrigins", "insertionCut")}
    positive_spends = check_spends([fresh], prior["registrations"], [s["nullifier"] for s in prior["spends"]])
    require(len(positive_spends) == 1, "fresh spend positive")
    negative("duplicate-nullifier", lambda: check_spends([fresh, fresh], prior["registrations"],
        [s["nullifier"] for s in prior["spends"]]), "duplicate nullifier")
    old = deepcopy(fresh)
    old["anchor"] = prior["registrations"][0]["root"]
    require(old["nullifier"] not in {s["nullifier"] for s in prior["spends"]}, "old anchor positive freshness")
    check_spends([old], prior["registrations"], [s["nullifier"] for s in prior["spends"]])
    # Model only: two spending transactions after coinbase. Spend (2, 1)
    # must see (1, 0) and (2, 0), but neither itself nor the later Spend.
    parent = [s["nullifier"] for s in prior["spends"]]
    synthetic = [dict(transaction=tx, spend=index, anchor=old["anchor"], nullifier=f"{n:064x}")
                 for n, (tx, index) in enumerate(((1, 0), (2, 0), (2, 1), (2, 2)), 1)]
    selected = check_spends(synthetic, prior["registrations"], parent)[2]
    expected = sorted([*parent, synthetic[0]["nullifier"], synthetic[1]["nullifier"]])
    origins = [r["height"] for r in prior["registrations"] if r["root"] == old["anchor"]]
    require(selected["insertionCut"] == expected and selected["anchorOrigins"] == origins,
            "wrong same-candidate Spend cut")
    result["candidate-prefix-cut"] = dict(classification="positive", stage="model-only", selected=selected)
    old["nullifier"] = prior["spends"][0]["nullifier"]
    check_spends([old], prior["registrations"][:1], [])
    negative("old-anchor-current-nullifiers", lambda: check_spends([old], prior["registrations"],
        [s["nullifier"] for s in prior["spends"]]), "duplicate nullifier")
    candidate = deepcopy(fresh)
    parent_roots = {r["root"] for r in prior["registrations"]}
    candidate["anchor"] = final["tree"]["root"]
    require(candidate["anchor"] not in parent_roots, "candidate root must be new")
    negative("candidate-root-not-parent-anchor", lambda: check_spends([candidate], prior["registrations"],
        [s["nullifier"] for s in prior["spends"]]), "unknown parent anchor")

    # Compare independently re-parsed bytes, not a projected actor field.
    frames = lines(output / "provenance.stdout.log")
    next(frames)
    for attempt, actor in zip(lines(output / "attempts.jsonl"), frames, strict=True):
        ident = attempt["request"]["id"]
        if actor["status"] == "refused":
            positive("failure-retains-state", lambda: check_state(actor["installed"], by_height[424]))
        if ident not in ("sapling-tree-h301", "sapling-tree-h429"):
            continue
        height = int(ident.split("h")[-1])
        original = source_events(bytes.fromhex(attempt["request"]["sourceHex"]), height)[3]
        txs = actor["block"]["transactions"]
        check_projection(txs, original)
        changed = deepcopy(txs)
        changed[1]["saplingSpends"][0]["anchor"] = by_height[0]["tree"]["root"]
        case = "v4-anchor-substitution" if height == 301 else "shared-anchor-substitution"
        negative(case, lambda: check_projection(changed, original), "original.saplingSpends[0].anchor: JSON value differs")
        if height == 429:
            # Mutant drops a serialized Spend under a hypothetical zero-value
            # assignment. There is deliberately no value input to the checker.
            changed[1]["saplingSpends"] = []
            negative("zero-value-spend", lambda: check_projection(changed, original),
                     "original.saplingSpends: JSON array length differs (0 != 1)")
        else:
            changed = deepcopy(txs)
            changed[1]["saplingCommitments"].reverse()
            negative("output-reordered", lambda: check_projection(changed, original),
                     "original.saplingCommitments[0]: JSON value differs")

    outputs = final["outputs"]
    require(len(outputs) > 2 and outputs[0]["cmu"] != outputs[1]["cmu"], "output mutation witnesses")
    # Force a repeated equal payload at distinct positions, then remove one;
    # equality of commitments never identifies source occurrences.
    repeated = deepcopy(outputs[:2])
    repeated[1]["cmu"] = repeated[0]["cmu"]
    values = [repeated[0]["cmu"]] * 2
    _output_positions(repeated, values)
    negative("output-deduplicated", lambda: _output_positions(repeated[:1], values), "output cardinality")
    values = [o["cmu"] for o in outputs]
    _output_positions(outputs, values)
    misindexed = outputs[:-1] + [dict(outputs[-1], position=len(final["spends"]) - 1)]
    negative("spend-indexed-output", lambda: _output_positions(misindexed, values), "original output position")
    repeated_origins = [r["height"] for r in prior["registrations"] if r["root"] == old["anchor"]]
    require(len(repeated_origins) > 1, "repeated root witness")
    def check_origins(origins):
        resolved, = check_spends([dict(fresh, anchor=old["anchor"])], prior["registrations"],
                                 [s["nullifier"] for s in prior["spends"]])
        require(origins == resolved["anchorOrigins"], "all eligible anchor origins")
    check_origins(repeated_origins)
    negative("false-unique-origin", lambda: check_origins(repeated_origins[:1]), "all eligible anchor origins")
    wrong_pool = [dict(outputs[0], pool="orchard"), *outputs[1:]]
    negative("pool-substitution", lambda: _output_positions(wrong_pool, values), "wrong pool")
    activation = by_height[reference["cases"]["activation"]["height"]]
    fabricated = _state(activation)
    fabricated["saplingTree"]["leafCount"] = 1
    negative("activation-fabrication", lambda: check_state(fabricated, activation), "tree differs from original interval history")
    epoch = by_height[reference["cases"]["h420-epoch"]["height"]]
    reset = _state(epoch)
    reset["saplingAnchors"] = _state(cuts[0])["saplingAnchors"]
    negative("epoch-reset-inventory", lambda: check_state(reset, epoch), "anchors exact ordered map")
    reset_balance = _state(epoch)
    require(reset_balance["saplingValueBalance"] != 0, "nonzero epoch balance witness")
    reset_balance["saplingValueBalance"] = 0
    negative("epoch-reset-balance", lambda: check_state(reset_balance, epoch), "Sapling balance differs")
    require(reference["cases"]["failure-continuation"]["height"] == 425, "failure continuation evidence")
    answers = {}
    record_primitive(answers, 0, 1, 1, "01" + "00" * 31)
    negative("pedersen-answer-drift", lambda: record_primitive(answers, 0, 1, 1, "02" + "00" * 31),
             "Pedersen answer drift")
    require(set(result) == set(CASES), "control inventory")
    return result
