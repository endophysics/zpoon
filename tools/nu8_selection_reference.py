"""Finite, supplied-data selection model; not a validator or runtime observation.

compare_ranking(candidates, active, *, base_height, base_work, activation,
                horizon, max_undo, anchor=None, allowed=None) returns JSON-friendly
{ranking, ineligible, work, common_height}. Each candidate is a dict with unique
``id``, immutable nonnegative ``rank``, ``status`` and ``path``. Path is a list
of {occurrence, bits, phase}; occurrences are original identity tokens, not hashes.
Paths are complete suffixes after the shared base. ``active`` is such a path.
Only status "checked" represents a fully checked history in this *model*;
other statuses include pending, future, unsupported, blocked and invalid.
``horizon`` is the minimum absolute common height, ``max_undo`` counts edges
from the active tip to the common cut, and ``anchor`` is an occurrence that must
be present in the base-relative candidate path. ``allowed`` is None or IDs
permitted by local policy. Ranks must be distinct across distinct notices.
Work is returned as decimal strings to preserve exactness in JSON consumers.
This function compares supplied model data, not real validation or publication.

compare_real_ranking(actual, candidates, active, **policy) compares an observed
ordered list of candidate IDs against compare_ranking's complete expected list.
It returns {matches, actual, expected, model}; callers must establish separately
that the supplied paths, statuses, notices and policy correspond to observations.
"""
from __future__ import annotations

from itertools import permutations, product
import json

U256 = 1 << 256


def compact_work(bits):
    """Independent SourceCompactWork arithmetic, following main work_reference."""
    if type(bits) is not int or not 0 <= bits < 1 << 32:
        raise ValueError("compact word must be u32")
    exponent, mantissa = bits >> 24, bits & 0x7fffff
    if bits & 0x800000:
        raise ValueError("negative target")
    target = (mantissa >> (8 * (3 - exponent)) if exponent <= 3
              else mantissa << (8 * (exponent - 3)))
    if not 0 < target < U256:
        raise ValueError("zero or overflowing target")
    return U256 // (target + 1)


def _check_path(path, base_height, activation):
    for i, edge in enumerate(path, 1):
        expected = "historical" if base_height + i < activation else "modern"
        if edge["phase"] != expected:
            raise ValueError("phase does not match absolute height")
        compact_work(edge["bits"])


def _common(a, b):
    n = 0
    for left, right in zip(a, b):
        if left != right:
            break
        n += 1
    return n


def compare_ranking(candidates, active, *, base_height, base_work, activation,
                    horizon, max_undo, anchor=None, allowed=None):
    """Rank all supplied eligible histories; see module docstring for signature."""
    if min(base_height, base_work, horizon, max_undo) < 0:
        raise ValueError("negative base or policy")
    _check_path(active, base_height, activation)
    ids, ranks = set(), set()
    eligible, rejected, totals, cuts = [], {}, {}, {}
    for c in candidates:
        name, rank, path = c["id"], c["rank"], c["path"]
        if name in ids or type(rank) is not int or rank < 0 or rank in ranks:
            raise ValueError("duplicate identity or invalid notice rank")
        ids.add(name)
        ranks.add(rank)
        _check_path(path, base_height, activation)
        cut = _common(active, path)
        cuts[name] = base_height + cut
        totals[name] = str(base_work + sum(compact_work(e["bits"]) for e in path))
        reason = None
        if c["status"] != "checked":
            reason = c["status"]
        elif allowed is not None and name not in allowed:
            reason = "policy"
        elif anchor is not None and all(e["occurrence"] != anchor for e in path):
            reason = "anchor"
        elif base_height + cut < horizon:
            reason = "horizon"
        elif len(active) - cut > max_undo:
            reason = "max_undo"
        if reason is None:
            eligible.append(c)
        else:
            rejected[name] = reason
    eligible.sort(key=lambda c: (-int(totals[c["id"]]), c["rank"]))
    return {"ranking": [c["id"] for c in eligible], "ineligible": rejected,
            "work": totals, "common_height": cuts}


def compare_real_ranking(actual, candidates, active, **policy):
    """Compare an observed ID list against supplied model inputs, without validating them."""
    if not isinstance(actual, list):
        raise ValueError("actual ranking must be a list")
    model = compare_ranking(candidates, active, **policy)
    return {"matches": actual == model["ranking"], "actual": list(actual),
            "expected": model["ranking"], "model": model}


def notice(ranks, identity):
    """Register one immutable notice; a repeat never receives a new rank."""
    if identity not in ranks:
        ranks[identity] = len(ranks)
    return ranks[identity]


def _edge(name, bits, height, activation=102):
    return {"occurrence": name, "bits": bits,
            "phase": "historical" if height < activation else "modern"}


def _candidate(name, rank, path, status="checked", completion=0):
    return {"id": name, "rank": rank, "path": path, "status": status,
            "completion": completion}


def _control(expected, mutant):
    return {"reference": expected, "mutant": mutant, "distinguished": expected != mutant}


def capacity_example():
    """The review's supplied checked model, not an accepted 1,025-edge chain."""
    chain = [_edge(str(h), 0x1d00ffff, h, activation=600) for h in range(600, 1625)]
    candidates = [_candidate('prefix', 1, chain[:-1]), _candidate('leaf', 2, chain)]
    model = compare_ranking(candidates, [], base_height=599, base_work=1, activation=600, horizon=0, max_undo=0)
    winner = model['ranking'][0]
    cost = 599 + len(next(c['path'] for c in candidates if c['id'] == winner)) - model['common_height'][winner]
    return {'winner': winner, 'ranking': model['ranking'], 'required': cost,
            'fitsLegacyLimit': cost <= 1024, 'fitsRaised': cost <= 1025}


def run():
    """Run deterministic exhaustive model controls; return JSON-friendly results."""
    light, heavy = 0x1d00ffff, 0x01010000
    a = _edge("a", light, 101)
    b = _edge("b", heavy, 101)
    c = _edge("c", light, 102)
    d = _edge("d", light, 103)
    active = [a, c, d]
    opts = dict(base_height=100, base_work=17, activation=102,
                horizon=100, max_undo=3)
    short = _candidate("short", 0, [b], completion=9)
    long = _candidate("long", 1, active, completion=0)
    tie = _candidate("tie", 2, [_edge("t", heavy, 101)], completion=0)
    pending = _candidate("pending", 3, [_edge("p", heavy, 101)], "pending")
    base = [short, long, tie, pending]
    expected = compare_ranking(base, active, **opts)

    # Enumerate storage permutations, status subsets and notice-rank permutations.
    checked = 0
    for statuses in product(("checked", "pending", "future", "blocked"), repeat=3):
        for ranks in permutations(range(3)):
            items = [dict(x, rank=r, status=s) for x, r, s in zip(base[:3], ranks, statuses)]
            want = sorted((x for x in items if x["status"] == "checked"),
                          key=lambda x: (-sum(compact_work(e["bits"]) for e in x["path"]), x["rank"]))
            order = [x["id"] for x in want]
            for storage in permutations(items):
                got = compare_ranking(storage, active, **opts)
                if got["ranking"] != order:
                    raise AssertionError((statuses, ranks, order, got))
                checked += 1

    ranks = {}
    first = notice(ranks, "short")
    notice(ranks, "tie")
    retry = notice(ranks, "short")
    deferred = _candidate("deferred", first, [b], "future")
    before = compare_ranking([deferred], active, **opts)["ranking"]
    after = compare_ranking([dict(deferred, status="checked")], active, **opts)["ranking"]
    resolved = compare_ranking([dict(pending, status="checked")], active, **opts)["ranking"]

    # Each control compares two model outcomes, not an actual production mutant.
    score = {k: int(v) for k, v in expected["work"].items()}
    tied = [short, tie]
    controls = {
        "incorrect_accumulation": _control(score["long"], 17 + compact_work(light)),
        "height_instead_of_work": _control(expected["ranking"][0], "long"),
        "modular_wrap": _control(3 * compact_work(heavy), (3 * compact_work(heavy)) % U256),
        "validation_first": _control(compare_ranking(tied, active, **opts)["ranking"][0],
                                     min(tied, key=lambda x: x["completion"])["id"]),
        "last_reception": _control(compare_ranking(tied, active, **opts)["ranking"][0],
                                   max(tied, key=lambda x: x["rank"])["id"]),
        "omitted_contender": _control(expected["ranking"][0], compare_ranking([long], active, **opts)["ranking"][0]),
    }
    state = {"pq": {"coin": ["payload", 7]}, "fdldf": 11,
             "anchor": {"root": "selected-value"}, "nullifier": {"key": "selected-value"},
             "reserve": 19}
    other = {"pq": {"coin": ["different", 7]}, "fdldf": 12,
             "anchor": {"root": "abandoned-value"}, "nullifier": {"key": "abandoned-value"},
             "reserve": 19}
    for key in ("pq", "fdldf", "anchor", "nullifier"):
        changed = dict(state, **{key: other[key]})
        projected_left = {k: v for k, v in state.items() if k != key}
        projected_right = {k: v for k, v in changed.items() if k != key}
        controls["dropped_" + key] = _control(state == changed, projected_left == projected_right)
    seed, already_activated = 19, True
    ticket_generation, current_generation = 4, 5
    controls.update({
        "seed_doubling": _control(seed + (0 if already_activated else seed), seed + seed),
        "stale_generation": _control(ticket_generation == current_generation,
                                     ticket_generation <= current_generation),
        "future_time_permanent": _control(after, before),
    })
    if not all(c["distinguished"] for c in controls.values()):
        raise AssertionError("countermodel failed to distinguish")
    return {"scope": "finite supplied-data model only; not validator or runtime execution",
            "exhaustive_cases": checked, "example": expected,
            "capacity": capacity_example(),
            "notice": {"first": first, "retry": retry, "registry": ranks},
            "future": {"before": before, "after": after},
            "unknown_parent_after_resolution": resolved,
            "countermodels": controls}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
