"""Exercise the mixed probe's actual map snapshot on post-installation faults."""
from utxo_provenance_evidence import (GENUINE_CASES, KEYED_ENCODING, check_snapshot,
                                      require, require_exact)


FAMILY = "utxo-keyed-snapshot-controls"
CASE_IDS = ("keyed-snapshot-healthy", "keyed-snapshot-relocated-coin", "keyed-snapshot-swapped-coins")


def _rows(frames):
    return [row for frame in frames if frame.get("component") == "utxos" for row in frame["entries"]]


def _key(row):
    return row["hash"], row["index"]


def _point(key):
    return dict(zip(("hash", "index"), key, strict=True))


def _without_utxo_entries(frames):
    return [frame | {"entries": len(frame["entries"])} if frame.get("component") == "utxos" else frame
            for frame in frames]


def run_controls(corpus, plan, launch) -> dict:
    """Replay the actual NU5 plan; fault only a copy of the installed map at H34."""
    case = GENUINE_CASES["same-block-and-repair"]
    height = case.through
    require_exact(corpus.profile_id, case.profile_id, FAMILY + "/profile")
    cut = next((i for i, step in enumerate(plan) if step.height == height and step.rejection is None), None)
    require(cut is not None and plan[cut].request["snapshot"], FAMILY + ": missing terminal snapshot in plan")
    # The fixture has two entries at H1. Use the genuine terminal cut so the
    # first move changes only one live binding and none of the stored coins.
    live = corpus.trace.boundary(height)
    first = live[0].point
    second = next(coin.point for coin in live if coin.point[0] != first[0])
    unused = (first[0], 1 + max(index for hash_, index in corpus.trace.key_universe(height) if hash_ == first[0]))
    variants = ({first: first}, {first: unused}, {first: second, second: first})
    commands = [{"kind": "snapshot-key-control", "moves": [{"from": _point(src), "to": _point(dst)}
                 for src, dst in variant.items()]} for variant in variants]
    prefix = [step.request for step in plan[:cut + 1]]
    observations = launch(FAMILY, [*prefix, *commands, commands[0]])
    require_exact(len(observations), len(prefix) + len(commands) + 1, FAMILY + "/response count")
    installed, healthy, relocated, swapped, restored = observations[-5:]
    state = {"height": height, "tip": corpus.trace.blocks[height].block_hash,
             "profileSha256": corpus.profile_sha256}
    require_exact(installed["outcome"], "accepted", FAMILY + "/installed parent")
    require_exact(installed["after"], state, FAMILY + "/installed identity")
    baseline = healthy["snapshot"]
    require_exact(baseline, installed["snapshot"], FAMILY + "/identity move snapshot")
    baseline_structure = _without_utxo_entries(baseline)
    require_exact(restored, healthy, FAMILY + "/installed state survived both fault observations")
    report = check_snapshot(baseline, corpus, height, keyed=True)
    baseline_rows = _rows(baseline)
    baseline_by_key = {_key(row): row for row in baseline_rows}
    evidence = []
    for id_, command, variant, response in zip(CASE_IDS, commands, variants, (healthy, relocated, swapped), strict=True):
        frames = response["snapshot"]
        require_exact(response, {"outcome": "snapshot-key-control", "state": state, "snapshot": frames}, id_)
        require_exact(_without_utxo_entries(frames), baseline_structure, id_ + "/unrelated snapshot frames")
        rows = _rows(frames)
        by_key = {_key(row): row for row in rows}
        require_exact(len(by_key), len(rows), id_ + "/unique map keys")
        require_exact(by_key, {variant.get(key, key): row | _point(variant[key]) if key in variant else row
                               for key, row in baseline_by_key.items()}, id_ + "/exact moved bindings and stored records")
        diagnostic = None
        if response is not healthy:
            label = f"{corpus.profile_id}/H{height}/candidate-inventory"
            if response is relocated:
                expected = f"{label}: extra, stale or duplicate coin {unused}"
            else:
                key = next(_key(row) for row in rows if _key(row) in variant)
                expected = f"{label}/coin/{key[0]}:{key[1]}/pointHash: expected {key[0]!r}, got {variant[key][0]!r}"
            try:
                check_snapshot(frames, corpus, height, keyed=True)
            except ValueError as error:
                diagnostic = str(error)
                require_exact(diagnostic, expected, id_ + "/comparator diagnostic")
            else:
                raise ValueError(f"{id_}: comparator accepted malformed map")
        evidence.append({"id": id_, "outcome": "accepted" if diagnostic is None else "fault-rejected",
                         "moves": command["moves"], "diagnostic": diagnostic})
    return {"scope": "post-installation snapshot fault injection (not consensus validation)",
            "utxoKeyEncoding": KEYED_ENCODING, "inventoryScope": report["scope"], "state": state,
            "block": corpus.trace.blocks[height].record(height), "inventoryCount": len(baseline_rows),
            "cases": evidence}
