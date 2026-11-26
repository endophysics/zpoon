"""Independent supplied-state nullifier membership and ordered-fold cases."""
from __future__ import annotations

from copy import deepcopy
from typing import Any, Iterator, Mapping

Json = dict[str, Any]

SCHEMA = "zpoon-neutral-nullifier-case-v1"
MAX_GENERATED_CASES = 256
PROFILE = "configured-regtest-nu62"
MAX_MONEY = 2_100_000_000_000_000

# These are the configured profile's genesis roots and ZIP-224 empty Orchard root.
SPROUT_ROOT = str(int("59d2cde5e65c1414c32ba54f0fe4bdb3d67618125286e6a191317917c812c6d7", 16))
SAPLING_ROOT = str(int("3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb", 16))
ORCHARD_ROOT = str(int("2fd8e51a03d9bbe2dd809831b1497aeb68a6e37ddf707ced4aa2d8dff13529ae", 16))

NAMESPACE_OBLIGATION = "operation:validation:historical-nullifier-uniqueness"
SAPLING_CROSS_POOL = "nullifier-sapling-cross-pool-same-value-separated"
CANOPY_CROSS_POOL = "nullifier-canopy-cross-pool-same-value-separated"

_ORIGIN = {
    "pinned": [
        "source:protocol:nullifierset",
        "source:protocol:transactions",
        "source:protocol:actionencodingandconsensus",
    ],
    "independentDerivation": (
        "A finite per-pool set model checks duplicate nullifiers within a transaction and against "
        "prior insertions. Sprout and Sapling are disjoint from Sapling activation; Orchard adds "
        "its own namespace at NU5, including actions with a disabled spend flag."
    ),
}


def _origin(*, scope: str) -> Json:
    return {**_ORIGIN, "scope": scope}


def _context(parent_height: int, candidate_height: int) -> Json:
    era = {(4, 5): "sapling", (106, 107): "canopy", (279, 280): "nu6"}.get(
        (parent_height, candidate_height))
    if era is None:
        raise ValueError("curated nullifier contexts must be configured Sapling, Canopy, or NU6")
    return {
        "profile": PROFILE,
        "parentHeight": parent_height,
        "candidateHeight": candidate_height,
        "era": era,
        "orchardApplicable": era == "nu6",
        "transactionFormat": "nu5" if era == "nu6" else "v4",
    }


def _empty_sets() -> Json:
    return {"sprout": [], "sapling": [], "orchard": []}


def _sets(value: Mapping[str, Any]) -> Json:
    return {pool: sorted((str(item) for item in value.get(pool, [])), key=int)
            for pool in ("sprout", "sapling", "orchard")}


def _insert(values: list[str], nullifier: int) -> bool:
    text = str(nullifier)
    if text in values:
        return False
    values.append(text)
    values.sort(key=int)
    return True


def _sprout_values(phase: Mapping[str, Any]) -> list[int]:
    return [int(nullifier) for pair in phase["sprout"] for nullifier in pair]


def _orchard_values(phase: Mapping[str, Any]) -> list[int]:
    orchard = phase["orchard"]
    return [] if orchard is None else [int(nullifier) for nullifier in orchard["nullifiers"]]


def _distinct(values: list[int]) -> bool:
    return len(values) == len(set(values))


def _transaction_result(before: Mapping[str, Any], phase: Mapping[str, Any], context: Mapping[str, Any]) -> tuple[Json, str | None, str | None]:
    """Model transaction-local uniqueness before ordered pool insertion."""
    if phase["orchard"] is not None and not context["orchardApplicable"]:
        raise ValueError("Orchard is unavailable in the selected nullifier context")
    pools = {
        "sprout": _sprout_values(phase),
        "sapling": [int(value) for value in phase["sapling"]],
        "orchard": _orchard_values(phase),
    }
    if any(not _distinct(values) for values in pools.values()):
        return _sets(before), "duplicate-nullifier", "transaction-checks"

    after = _sets(before)
    for pool, values in pools.items():
        for nullifier in values:
            if not _insert(after[pool], nullifier):
                return _sets(before), "duplicate-nullifier", "nullifier-insertion"
    return after, None, None


def _transaction_argument(phase: Mapping[str, Any], context: Mapping[str, Any], index: int) -> Json:
    orchard = phase["orchard"]
    has_orchard = orchard is not None
    if has_orchard and phase["sprout"]:
        raise ValueError("a v5 Orchard transaction cannot carry a Sprout JoinSplit")
    version = 5 if has_orchard else 4
    return {
        "id": phase["id"],
        "role": phase["role"],
        "hash": str(1000 + index),
        "version": version,
        "versionGroupId": 0x26A7270A if version == 5 else 0x892F2085,
        "consensusBranchId": "c8e71055" if version == 5 else None,
        "authDigest": "1" if version == 5 else None,
        "inputs": [],
        "outputs": [],
        "sprout": [
            {"anchor": SPROUT_ROOT, "nullifiers": [str(pair[0]), str(pair[1])]} for pair in phase["sprout"]
        ],
        "sapling": [{"anchor": SAPLING_ROOT, "nullifier": str(value)} for value in phase["sapling"]],
        "saplingCommitments": [] if not phase["sapling"] else ["42"],
        "orchard": None if orchard is None else {
            "anchor": ORCHARD_ROOT,
            "enableSpends": bool(orchard["enableSpends"]),
            "enableOutputs": bool(orchard["enableOutputs"]),
            "nullifiers": [str(value) for value in orchard["nullifiers"]],
        },
    }


def _decoded_sequence(record: Mapping[str, Any]) -> Json:
    context = _context(record["parentHeight"], record["candidateHeight"])
    return {
        "context": context,
        "stateBefore": {"nullifiers": _sets(record["stateBefore"]), "orchardActive": context["orchardApplicable"]},
        "transactions": [_transaction_argument(phase, context, index)
                         for index, phase in enumerate(record["phases"])],
    }
def _decoded_worker(record: Mapping[str, Any]) -> Json:
    context = _context(record["parentHeight"], record["candidateHeight"])
    rejected = _phase("duplicate", "duplicate", sapling=[record["rejectedNullifier"]])
    healthy = _phase("healthy", "continuation", sapling=[record["healthyNullifier"]])
    return {
        "context": context,
        "stateBefore": {
            "nullifiers": _sets(record["stateBefore"]),
            "orchardActive": context["orchardApplicable"],
            "historyPrerequisite": {"branch": "e9ff75a6", "leafCount": 1},
        },
        "rejectedTransaction": _transaction_argument(rejected, context, 0),
        "healthyTransaction": _transaction_argument(healthy, context, 1),
    }


def _model_worker(record: Mapping[str, Any]) -> Json:
    before = _sets(record["stateBefore"])
    after = deepcopy(before)
    if not _insert(after["sapling"], int(record["healthyNullifier"])):
        raise ValueError("healthy worker nullifier must differ from supplied state")
    return {
        "stage": "worker-nullifier-sequence",
        "outcome": "accept",
        "rejected": {
            "stage": "prepare", "outcome": "reject", "reason": "duplicate-nullifier",
            "pending": "none", "returnedNullifiers": before,
        },
        "healthy": {
            "stage": "finalize", "outcome": "accept", "height": record["candidateHeight"],
            "nullifiers": after,
        },
        "nativeCrypto": "supplied-successful-receipts",
    }




def _model_sequence(record: Mapping[str, Any]) -> Json:
    context = _context(record["parentHeight"], record["candidateHeight"])
    transactions = record["phases"]
    ordered_state = _sets(record["stateBefore"])
    ordered: Json = {"stage": "ordered-fold", "outcome": "accept", "stateAfter": _sets(ordered_state)}
    for phase in transactions:
        after, reason, stage = _transaction_result(ordered_state, phase, context)
        if reason is not None:
            ordered = {"stage": stage, "outcome": "reject", "reason": reason}
            break
        ordered_state = after
        ordered = {"stage": "ordered-fold", "outcome": "accept", "stateAfter": _sets(ordered_state)}

    current = _sets(record["stateBefore"])
    phases: list[Json] = []
    for phase in transactions:
        after, reason, stage = _transaction_result(current, phase, context)
        if reason is None:
            current = after
            phases.append({
                "id": phase["id"], "role": phase["role"], "outcome": "accept",
                "nullifiersAfter": _sets(current),
            })
        else:
            phases.append({
                "id": phase["id"], "role": phase["role"], "stage": stage, "outcome": "reject",
                "reason": reason, "returnedFold": "not-returned", "retainedNullifiers": _sets(current),
            })
    return {
        "stage": "ordered-nullifier-sequence",
        "outcome": ordered["outcome"],
        "pool": record["pool"],
        "ordered": ordered,
        "phases": phases,
        "stateAfter": _sets(current),
        "nativeCrypto": "not-executed-supplied-context",
    }


def _helper_entries(pool: str, entries: Any, *, flags: Mapping[str, Any] | None = None) -> Json:
    if pool == "sprout":
        return {"joinSplits": [{"anchor": "0", "nullifiers": [str(pair[0]), str(pair[1])]} for pair in entries]}
    if pool == "sapling":
        return {"spends": [{"anchor": "0", "nullifier": str(value)} for value in entries]}
    if pool == "orchard":
        assert flags is not None
        return {
            "bundle": {
                "anchor": "0", "enableSpends": bool(flags["enableSpends"]),
                "enableOutputs": bool(flags["enableOutputs"]), "nullifiers": [str(value) for value in entries],
            }
        }
    raise ValueError(f"unknown nullifier pool: {pool}")


def _model_helper(record: Mapping[str, Any]) -> Json:
    pool = record["pool"]
    current = _sets({pool: record["initialNullifiers"]})[pool]
    if pool == "sprout":
        values = [int(value) for pair in record["entries"] for value in pair]
    else:
        values = [int(value) for value in record["entries"]]
    for value in values:
        if not _insert(current, value):
            return {
                "stage": "nullifier-helper", "outcome": "reject", "pool": pool,
                "reason": "duplicate-nullifier", "returnedSet": "not-returned",
                "retainedNullifiers": _sets({pool: record["initialNullifiers"]})[pool],
                "nativeCrypto": "not-executed-supplied-context",
            }
    return {
        "stage": "nullifier-helper", "outcome": "accept", "pool": pool,
        "nullifiersAfter": current, "nativeCrypto": "not-executed-supplied-context",
    }


def _decoded_helper(record: Mapping[str, Any]) -> Json:
    return {
        "pool": record["pool"],
        "initialNullifiers": _sets({record["pool"]: record["initialNullifiers"]})[record["pool"]],
        "entries": _helper_entries(record["pool"], record["entries"], flags=record.get("flags")),
    }


def _case(case_id: str, obligation: str, input_record: Json, expected: Json, decoded: Json, *, scope: str) -> Json:
    if case_id.lower() != case_id or not case_id.replace("-", "").isalnum():
        raise ValueError(f"case id is not stable kebab form: {case_id}")
    return {
        "id": case_id,
        "domain": "transition",
        "obligation": obligation,
        "level": "component",
        "input": input_record,
        "decodedInput": decoded,
        "expected": expected,
        "origin": _origin(scope=scope),
    }


def _helper_case(case_id: str, pool: str, initial: list[int], entries: Any, *, flags: Json | None = None) -> Json:
    record: Json = {
        "schema": SCHEMA,
        "op": "nullifier-helper",
        "pool": pool,
        "initialNullifiers": initial,
        "entries": entries,
    }
    if flags is not None:
        record["flags"] = flags
    obligation = {
        "sprout": "rule:pool:sprout-historical",
        "sapling": "rule:pool:sapling",
        "orchard": "rule:pool:orchard",
    }[pool]
    return _case(
        case_id, obligation, record, _model_helper(record), _decoded_helper(record),
        scope=("Direct production membership/insertion helper only; no transaction shape, anchor lookup, "
               "native proof, authorization, or worker finalization is claimed."),
    )


def _sequence_case(case_id: str, pool: str, parent_height: int, state_before: Json, phases: list[Json], *, obligation: str | None = None) -> Json:
    record: Json = {
        "schema": SCHEMA,
        "op": "nullifier-ordered-sequence",
        "pool": pool,
        "parentHeight": parent_height,
        "candidateHeight": parent_height + 1,
        "stateBefore": {namespace: sorted((int(value) for value in state_before.get(namespace, [])))
                        for namespace in ("sprout", "sapling", "orchard")},
        "phases": phases,
    }
    if obligation is None:
        obligation = {
            "sprout": "rule:pool:sprout-historical",
            "sapling": "rule:pool:sapling",
            "orchard": "rule:pool:orchard",
        }[pool]
    return _case(
        case_id, obligation, record, _model_sequence(record), _decoded_sequence(record),
        scope=("Actual applyOrdinary/applyOrdinaries against a supplied finite state. Every curated transaction "
               "has a selected format, zero-valued valid balances, and current Sapling/Orchard anchors. "
               "No native proof, authorization receipt, full block, or persistence claim is made."),
    )
def _worker_case(case_id: str, state_before: Json, rejected_nullifier: int, healthy_nullifier: int) -> Json:
    record: Json = {
        "schema": SCHEMA,
        "op": "nullifier-worker-sequence",
        "parentHeight": 279,
        "candidateHeight": 280,
        "stateBefore": {namespace: sorted((int(value) for value in state_before.get(namespace, [])))
                        for namespace in ("sprout", "sapling", "orchard")},
        "rejectedNullifier": rejected_nullifier,
        "healthyNullifier": healthy_nullifier,
    }
    return _case(
        case_id, "rule:pool:sapling", record, _model_worker(record), _decoded_worker(record),
        scope=("Actual workerPrepare rejection and workerFinalize acceptance over a supplied NU6 state. "
               "The successful receipts are explicit supplied native premises, not proof or authorization execution."),
    )




def _phase(identifier: str, role: str, *, sprout: list[list[int]] | None = None,
           sapling: list[int] | None = None, orchard: Json | None = None) -> Json:
    return {
        "id": identifier,
        "role": role,
        "sprout": sprout or [],
        "sapling": sapling or [],
        "orchard": orchard,
    }


def _orchard(nullifiers: list[int], *, spends: bool = False, outputs: bool = True) -> Json:
    return {"enableSpends": spends, "enableOutputs": outputs, "nullifiers": nullifiers}


def _curated_cases() -> Iterator[Json]:
    # The helper witnesses force each concrete insertion function's own membership branch.
    yield _helper_case("nullifier-sprout-helper-intra-duplicate", "sprout", [], [[101, 101]])
    yield _helper_case("nullifier-sprout-helper-prior-duplicate", "sprout", [111], [[111, 112]])
    yield _helper_case("nullifier-sprout-helper-distinct", "sprout", [120], [[121, 122], [123, 124]])
    yield _helper_case("nullifier-sapling-helper-intra-duplicate", "sapling", [], [201, 201])
    yield _helper_case("nullifier-sapling-helper-prior-duplicate", "sapling", [211], [211, 212])
    yield _helper_case("nullifier-sapling-helper-distinct", "sapling", [220], [221, 222])
    disabled = {"enableSpends": False, "enableOutputs": True}
    yield _helper_case("nullifier-orchard-helper-disabled-intra-duplicate", "orchard", [], [301, 301], flags=disabled)
    yield _helper_case("nullifier-orchard-helper-disabled-prior-duplicate", "orchard", [311], [311, 312], flags=disabled)
    yield _helper_case("nullifier-orchard-helper-disabled-distinct", "orchard", [320], [321, 322], flags=disabled)
    # These reach transactionChecks' actual intra-transaction predicates, unlike the direct helpers above.
    yield _sequence_case("nullifier-sprout-ordinary-intra-transaction", "sprout", 279, _empty_sets(), [
        _phase("duplicate", "duplicate", sprout=[[351, 351]]),
    ])
    yield _sequence_case("nullifier-sapling-ordinary-intra-transaction", "sapling", 279, _empty_sets(), [
        _phase("duplicate", "duplicate", sapling=[361, 361]),
    ])
    yield _sequence_case("nullifier-orchard-disabled-ordinary-intra-bundle", "orchard", 279, _empty_sets(), [
        _phase("duplicate", "duplicate", sapling=[371], orchard=_orchard([371, 371], spends=False, outputs=True)),
    ])


    # A rejected duplicate returns no Fold; the healthy phase applies to the last successful Fold.
    yield _sequence_case("nullifier-sprout-ordinary-duplicate-continuation", "sprout", 279, _empty_sets(), [
        _phase("first", "initial", sprout=[[401, 402]]),
        _phase("duplicate", "duplicate", sprout=[[401, 403]]),
        _phase("healthy", "continuation", sprout=[[404, 405]]),
    ])
    yield _sequence_case("nullifier-sapling-ordinary-duplicate-continuation", "sapling", 279, _empty_sets(), [
        _phase("first", "initial", sapling=[501]),
        _phase("duplicate", "duplicate", sapling=[501]),
        _phase("healthy", "continuation", sapling=[502]),
    ])
    yield _sequence_case("nullifier-orchard-disabled-ordinary-duplicate-continuation", "orchard", 279, _empty_sets(), [
        _phase("first", "initial", sapling=[1601], orchard=_orchard([601], spends=False, outputs=True)),
        _phase("duplicate", "duplicate", sapling=[1602], orchard=_orchard([601], spends=False, outputs=True)),
        _phase("healthy", "continuation", sapling=[1603], orchard=_orchard([602], spends=False, outputs=True)),
    ])
    yield _worker_case("nullifier-sapling-worker-prior-duplicate-continuation",
                       {"sprout": [], "sapling": [1001], "orchard": []}, 1001, 1002)


    # These start with a prior accepted supplied state rather than relying on an in-candidate insertion.
    yield _sequence_case("nullifier-sprout-ordinary-prior-state", "sprout", 279, {"sprout": [701], "sapling": [], "orchard": []}, [
        _phase("prior", "duplicate", sprout=[[701, 702]]),
        _phase("healthy", "continuation", sprout=[[703, 704]]),
    ])
    yield _sequence_case("nullifier-sapling-ordinary-prior-state", "sapling", 279, {"sprout": [], "sapling": [711], "orchard": []}, [
        _phase("prior", "duplicate", sapling=[711]),
        _phase("healthy", "continuation", sapling=[712]),
    ])
    yield _sequence_case("nullifier-orchard-disabled-ordinary-prior-state", "orchard", 279, {"sprout": [], "sapling": [], "orchard": [721]}, [
        _phase("prior", "duplicate", sapling=[1701], orchard=_orchard([721], spends=False, outputs=True)),
        _phase("healthy", "continuation", sapling=[1702], orchard=_orchard([722], spends=False, outputs=True)),
    ])

    yield _sequence_case("nullifier-sprout-ordinary-distinct-positive", "sprout", 279, _empty_sets(), [
        _phase("first", "initial", sprout=[[801, 802]]),
        _phase("healthy", "continuation", sprout=[[803, 804]]),
    ])
    yield _sequence_case("nullifier-sapling-ordinary-distinct-positive", "sapling", 279, _empty_sets(), [
        _phase("first", "initial", sapling=[811]),
        _phase("healthy", "continuation", sapling=[812]),
    ])
    yield _sequence_case("nullifier-orchard-disabled-ordinary-distinct-positive", "orchard", 279, _empty_sets(), [
        _phase("first", "initial", sapling=[1801], orchard=_orchard([821], spends=False, outputs=True)),
        _phase("healthy", "continuation", sapling=[1802], orchard=_orchard([822], spends=False, outputs=True)),
    ])

    yield _sequence_case(SAPLING_CROSS_POOL, "cross-pool", 4, _empty_sets(), [
        _phase("cross", "positive", sprout=[[891, 892]], sapling=[891]),
    ], obligation=NAMESPACE_OBLIGATION)
    yield _sequence_case(CANOPY_CROSS_POOL, "cross-pool", 106, _empty_sets(), [
        _phase("cross", "positive", sprout=[[901, 902]], sapling=[901]),
    ], obligation=NAMESPACE_OBLIGATION)
    yield _sequence_case("nullifier-nu6-cross-pool-same-value-separated", "cross-pool", 279, _empty_sets(), [
        _phase("v4-cross", "positive", sprout=[[911, 912]], sapling=[911]),
        _phase("v5-orchard", "continuation", sapling=[913], orchard=_orchard([911], spends=False, outputs=True)),
    ], obligation=NAMESPACE_OBLIGATION)


def iter_cases(*, seed: int, generated: int) -> Iterator[Json]:
    """Yield deterministic curated nullifier cases; this bounded slice has no generated family."""
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer")
    if isinstance(generated, bool) or not isinstance(generated, int) or not 0 <= generated <= MAX_GENERATED_CASES:
        raise ValueError(f"generated must be between 0 and {MAX_GENERATED_CASES}")
    del seed, generated
    seen: set[str] = set()
    for case in _curated_cases():
        if case["id"] in seen:
            raise ValueError(f"duplicate case id: {case['id']}")
        seen.add(case["id"])
        yield case
