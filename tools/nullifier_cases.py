"""Independent supplied-state nullifier membership and ordered-fold cases."""
from __future__ import annotations

from copy import deepcopy
from typing import Any, Iterator, Mapping

Json = dict[str, Any]

SCHEMA = "zpoon-neutral-nullifier-case-v1"
MAX_GENERATED_CASES = 256
PROFILE = "configured-regtest-nu63"
MAX_MONEY = 2_100_000_000_000_000

# These are the configured profile's genesis roots and ZIP-224 empty Orchard root.
SPROUT_ROOT = str(int("59d2cde5e65c1414c32ba54f0fe4bdb3d67618125286e6a191317917c812c6d7", 16))
SAPLING_ROOT = str(int("3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb", 16))
ORCHARD_ROOT = str(int("2fd8e51a03d9bbe2dd809831b1497aeb68a6e37ddf707ced4aa2d8dff13529ae", 16))

NAMESPACE_OBLIGATION = "operation:validation:historical-nullifier-uniqueness"
SAPLING_CROSS_POOL = "nullifier-sapling-cross-pool-same-value-separated"
CANOPY_CROSS_POOL = "nullifier-canopy-cross-pool-same-value-separated"
IRONWOOD_CROSS_POOL = "nullifier-nu63-orchard-ironwood-same-value-separated"
IRONWOOD_GENERATED_FAMILY = "nullifier-ironwood-lcg-v1"
NAMESPACES = ("sprout", "sapling", "orchard", "ironwood")

_CONTEXTS = {
    (4, 5): ("sapling", False, False, "v4"),
    (106, 107): ("canopy", False, False, "v4"),
    (279, 280): ("nu6", True, False, "nu5"),
    (418, 419): ("nu6-2", True, False, "nu5"),
    (419, 420): ("nu6-3", True, True, "nu6-3"),
    (420, 421): ("nu6-3", True, True, "nu6-3"),
    (421, 422): ("nu6-3", True, True, "nu6-3"),
    (478, 479): ("nu6-3", True, True, "nu6-3"),
}
_BRANCHES = {"nu6": "c8e71055", "nu6-2": "5437f330", "nu6-3": "37a5165b"}

_ORIGIN = {
    "pinned": [
        "source:protocol:nullifierset",
        "source:protocol:transactions",
        "source:protocol:actionencodingandconsensus",
    ],
    "independentDerivation": (
        "A finite per-pool set model checks duplicate nullifiers within a transaction and against "
        "prior insertions. Sprout, Sapling, Orchard, and Ironwood use independent namespaces; "
        "disabled Actions retain their serialized nullifiers."
    ),
}


def _origin(*, scope: str) -> Json:
    return {**_ORIGIN, "scope": scope}


def _require_exact_fields(value: Mapping[str, Any], allowed: tuple[str, ...], *, subject: str) -> None:
    unknown = sorted(set(value) - set(allowed))
    missing = sorted(set(allowed) - set(value))
    if unknown:
        raise ValueError(f"unknown {subject} fields: {unknown}")
    if missing:
        raise ValueError(f"missing {subject} fields: {missing}")


def _context(parent_height: int, candidate_height: int) -> Json:
    selected = _CONTEXTS.get((parent_height, candidate_height))
    if selected is None:
        raise ValueError("curated nullifier contexts must be configured Sapling, Canopy, NU6, NU6.2, or NU6.3")
    era, orchard, ironwood, transaction_format = selected
    return {
        "profile": PROFILE,
        "parentHeight": parent_height,
        "candidateHeight": candidate_height,
        "era": era,
        "orchardApplicable": orchard,
        "ironwoodApplicable": ironwood,
        "transactionFormat": transaction_format,
    }


def _empty_sets() -> Json:
    return {pool: [] for pool in NAMESPACES}


def _sets(value: Mapping[str, Any]) -> Json:
    _require_exact_fields(value, NAMESPACES, subject="nullifier state")
    return {pool: sorted((str(item) for item in value[pool]), key=int) for pool in NAMESPACES}


def _insert(values: list[str], nullifier: int) -> bool:
    text = str(nullifier)
    if text in values:
        return False
    values.append(text)
    values.sort(key=int)
    return True


def _sprout_values(phase: Mapping[str, Any]) -> list[int]:
    return [int(nullifier) for pair in phase["sprout"] for nullifier in pair]


def _action_values(phase: Mapping[str, Any], pool: str) -> list[int]:
    bundle = phase[pool]
    return [] if bundle is None else [int(nullifier) for nullifier in bundle["nullifiers"]]


def _distinct(values: list[int]) -> bool:
    return len(values) == len(set(values))


def _transaction_result(
    before: Mapping[str, Any], phase: Mapping[str, Any], context: Mapping[str, Any],
) -> tuple[Json, str | None, str | None]:
    """Model transaction-local uniqueness before ordered pool insertion."""
    _sets(before)
    _require_exact_fields(phase, ("id", "role", "sprout", "sapling", "orchard", "ironwood"), subject="phase")
    if phase["orchard"] is not None and not context["orchardApplicable"]:
        return _sets(before), "transaction-version", "transaction-checks"
    if phase["ironwood"] is not None and not context["ironwoodApplicable"]:
        return _sets(before), "transaction-version", "transaction-checks"
    pools = {
        "sprout": _sprout_values(phase),
        "sapling": [int(value) for value in phase["sapling"]],
        "orchard": _action_values(phase, "orchard"),
        "ironwood": _action_values(phase, "ironwood"),
    }
    if any(not _distinct(values) for values in pools.values()):
        return _sets(before), "duplicate-nullifier", "transaction-checks"

    after = _sets(before)
    for pool, values in pools.items():
        for nullifier in values:
            if not _insert(after[pool], nullifier):
                return _sets(before), "duplicate-nullifier", "nullifier-insertion"
    return after, None, None


def _bundle_argument(bundle: Mapping[str, Any] | None) -> Json | None:
    if bundle is None:
        return None
    _require_exact_fields(bundle, ("enableSpends", "enableOutputs", "nullifiers"), subject="Action bundle")
    return {
        "anchor": ORCHARD_ROOT,
        "enableSpends": bool(bundle["enableSpends"]),
        "enableOutputs": bool(bundle["enableOutputs"]),
        "nullifiers": [str(value) for value in bundle["nullifiers"]],
    }


def _transaction_argument(phase: Mapping[str, Any], context: Mapping[str, Any], index: int) -> Json:
    _require_exact_fields(phase, ("id", "role", "sprout", "sapling", "orchard", "ironwood"), subject="phase")
    orchard = phase["orchard"]
    ironwood = phase["ironwood"]
    has_orchard = orchard is not None
    has_ironwood = ironwood is not None
    if (has_orchard or has_ironwood) and phase["sprout"]:
        raise ValueError("a v5 or v6 Action transaction cannot carry a Sprout JoinSplit")
    version = 6 if has_ironwood else 5 if has_orchard else 4
    return {
        "id": phase["id"],
        "role": phase["role"],
        "hash": str(1000 + index),
        "version": version,
        "versionGroupId": 0xD884B698 if version == 6 else 0x26A7270A if version == 5 else 0x892F2085,
        "consensusBranchId": _BRANCHES[context["era"]] if version >= 5 else None,
        "authDigest": "1" if version >= 5 else None,
        "inputs": [],
        "outputs": [],
        "sprout": [
            {"anchor": SPROUT_ROOT, "nullifiers": [str(pair[0]), str(pair[1])]} for pair in phase["sprout"]
        ],
        "sapling": [{"anchor": SAPLING_ROOT, "nullifier": str(value)} for value in phase["sapling"]],
        "saplingCommitments": [] if not phase["sapling"] else ["42"],
        "orchard": _bundle_argument(orchard),
        "ironwood": _bundle_argument(ironwood),
    }


def _parent_pool_activity(parent_height: int) -> tuple[bool, bool]:
    return parent_height >= 108, parent_height >= 420


def _decoded_sequence(record: Mapping[str, Any]) -> Json:
    context = _context(record["parentHeight"], record["candidateHeight"])
    orchard_active, ironwood_active = _parent_pool_activity(record["parentHeight"])
    return {
        "context": context,
        "stateBefore": {
            "nullifiers": _sets(record["stateBefore"]),
            "orchardActive": orchard_active,
            "ironwoodActive": ironwood_active,
        },
        "transactions": [_transaction_argument(phase, context, index)
                         for index, phase in enumerate(record["phases"])],
    }


def _decoded_worker(record: Mapping[str, Any]) -> Json:
    context = _context(record["parentHeight"], record["candidateHeight"])
    orchard_active, ironwood_active = _parent_pool_activity(record["parentHeight"])
    rejected = _phase("duplicate", "duplicate", sapling=[record["rejectedNullifier"]])
    healthy = _phase("healthy", "continuation", sapling=[record["healthyNullifier"]])
    return {
        "context": context,
        "stateBefore": {
            "nullifiers": _sets(record["stateBefore"]),
            "orchardActive": orchard_active,
            "ironwoodActive": ironwood_active,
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

def _activation_ironwood_phase(record: Mapping[str, Any]) -> Json:
    return _phase(
        "activation", "positive",
        ironwood=_ironwood([int(record["ironwoodNullifier"])], spends=True, outputs=True),
    )


def _decoded_ironwood_activation_worker(record: Mapping[str, Any]) -> Json:
    context = _context(record["parentHeight"], record["candidateHeight"])
    orchard_active, ironwood_active = _parent_pool_activity(record["parentHeight"])
    phase = _activation_ironwood_phase(record)
    return {
        "context": context,
        "stateBefore": {
            "nullifiers": _sets(record["stateBefore"]),
            "orchardActive": orchard_active,
            "ironwoodActive": ironwood_active,
            "historyPrerequisite": {"branch": "5437f330", "leafCount": 1},
        },
        "activationTransaction": _transaction_argument(phase, context, 0),
    }


def _model_ironwood_activation_worker(record: Mapping[str, Any]) -> Json:
    before = _sets(record["stateBefore"])
    if before["ironwood"]:
        raise ValueError("Ironwood must be empty before NU6.3 activation")
    after = deepcopy(before)
    if not _insert(after["ironwood"], int(record["ironwoodNullifier"])):
        raise ValueError("activation Ironwood nullifier must be fresh")
    return {
        "stage": "worker-ironwood-activation-installation",
        "outcome": "accept",
        "prepared": {"stage": "prepare", "outcome": "accept", "pending": "present"},
        "installed": {
            "stage": "finalize",
            "outcome": "accept",
            "height": record["candidateHeight"],
            "ironwoodActive": True,
            "ironwoodLeafCount": 1,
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
    if pool in {"orchard", "ironwood"}:
        if flags is None:
            raise ValueError(f"{pool} helper requires Action flags")
        _require_exact_fields(flags, ("enableSpends", "enableOutputs"), subject=f"{pool} flags")
        return {
            "bundle": {
                "anchor": "0", "enableSpends": bool(flags["enableSpends"]),
                "enableOutputs": bool(flags["enableOutputs"]), "nullifiers": [str(value) for value in entries],
            }
        }
    raise ValueError(f"unknown nullifier pool: {pool}")


def _set_values(values: list[int] | list[str]) -> list[str]:
    return sorted((str(value) for value in values), key=int)


def _model_helper(record: Mapping[str, Any]) -> Json:
    pool = record["pool"]
    if pool not in NAMESPACES:
        raise ValueError(f"unknown nullifier pool: {pool}")
    current = _set_values(record["initialNullifiers"])
    if pool == "sprout":
        values = [int(value) for pair in record["entries"] for value in pair]
    else:
        values = [int(value) for value in record["entries"]]
    for value in values:
        if not _insert(current, value):
            return {
                "stage": "nullifier-helper", "outcome": "reject", "pool": pool,
                "reason": "duplicate-nullifier", "returnedSet": "not-returned",
                "retainedNullifiers": _set_values(record["initialNullifiers"]),
                "nativeCrypto": "not-executed-supplied-context",
            }
    return {
        "stage": "nullifier-helper", "outcome": "accept", "pool": pool,
        "nullifiersAfter": current, "nativeCrypto": "not-executed-supplied-context",
    }


def _decoded_helper(record: Mapping[str, Any]) -> Json:
    return {
        "pool": record["pool"],
        "initialNullifiers": _set_values(record["initialNullifiers"]),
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
        "ironwood": "rule:pool:ironwood-historical",
    }[pool]
    return _case(
        case_id, obligation, record, _model_helper(record), _decoded_helper(record),
        scope=("Direct production membership/insertion helper only; no transaction shape, anchor lookup, "
               "native proof, authorization, or worker finalization is claimed."),
    )


def _normalized_state(state_before: Mapping[str, Any]) -> Json:
    unknown = sorted(set(state_before) - set(NAMESPACES))
    if unknown:
        raise ValueError(f"unknown nullifier state fields: {unknown}")
    normalized = {**_empty_sets(), **state_before}
    return {namespace: sorted((int(value) for value in normalized[namespace])) for namespace in NAMESPACES}


def _sequence_case(
    case_id: str, pool: str, parent_height: int, state_before: Json, phases: list[Json],
    *, obligation: str | None = None,
) -> Json:
    record: Json = {
        "schema": SCHEMA,
        "op": "nullifier-ordered-sequence",
        "pool": pool,
        "parentHeight": parent_height,
        "candidateHeight": parent_height + 1,
        "stateBefore": _normalized_state(state_before),
        "phases": phases,
    }
    if obligation is None:
        obligation = {
            "sprout": "rule:pool:sprout-historical",
            "sapling": "rule:pool:sapling",
            "orchard": "rule:pool:orchard",
            "ironwood": "rule:pool:ironwood-historical",
        }[pool]
    return _case(
        case_id, obligation, record, _model_sequence(record), _decoded_sequence(record),
        scope=("Actual applyOrdinary/applyOrdinaries against a supplied finite state. Every curated transaction "
               "has a selected format, zero-valued valid balances, and current Sapling/Orchard/Ironwood anchors. "
               "No native proof, authorization receipt, full block, or persistence claim is made."),
    )


def _worker_case(case_id: str, state_before: Json, rejected_nullifier: int, healthy_nullifier: int) -> Json:
    record: Json = {
        "schema": SCHEMA,
        "op": "nullifier-worker-sequence",
        "parentHeight": 279,
        "candidateHeight": 280,
        "stateBefore": _normalized_state(state_before),
        "rejectedNullifier": rejected_nullifier,
        "healthyNullifier": healthy_nullifier,
    }
    return _case(
        case_id, "rule:pool:sapling", record, _model_worker(record), _decoded_worker(record),
        scope=("Actual workerPrepare rejection and workerFinalize acceptance over a supplied NU6 state. "
               "The successful receipts are explicit supplied native premises, not proof or authorization execution."),
    )

def _ironwood_activation_worker_case(case_id: str, state_before: Json, ironwood_nullifier: int) -> Json:
    record: Json = {
        "schema": SCHEMA,
        "op": "nullifier-ironwood-activation-worker-installation",
        "parentHeight": 419,
        "candidateHeight": 420,
        "stateBefore": _normalized_state(state_before),
        "ironwoodNullifier": ironwood_nullifier,
    }
    return _case(
        case_id,
        "rule:pool:ironwood-historical",
        record,
        _model_ironwood_activation_worker(record),
        _decoded_ironwood_activation_worker(record),
        scope=("Actual workerPrepare and workerFinalize at configured NU6.3 activation. The H419 parent "
               "retains seeded predecessor namespaces while Ironwood is inactive and empty; all successful "
               "receipt results are explicit supplied native premises, not cryptographic execution."),
    )


def _phase(identifier: str, role: str, *, sprout: list[list[int]] | None = None,
           sapling: list[int] | None = None, orchard: Json | None = None,
           ironwood: Json | None = None) -> Json:
    return {
        "id": identifier,
        "role": role,
        "sprout": sprout or [],
        "sapling": sapling or [],
        "orchard": orchard,
        "ironwood": ironwood,
    }


def _orchard(nullifiers: list[int], *, spends: bool = False, outputs: bool = True) -> Json:
    return {"enableSpends": spends, "enableOutputs": outputs, "nullifiers": nullifiers}


def _ironwood(nullifiers: list[int], *, spends: bool = False, outputs: bool = True) -> Json:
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
    yield _helper_case("nullifier-ironwood-helper-disabled-intra-duplicate", "ironwood", [], [331, 331], flags=disabled)
    yield _helper_case("nullifier-ironwood-helper-disabled-prior-duplicate", "ironwood", [341], [341, 342], flags=disabled)
    yield _helper_case("nullifier-ironwood-helper-disabled-distinct", "ironwood", [350], [351, 352], flags=disabled)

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
    yield _sequence_case("nullifier-ironwood-disabled-ordinary-intra-bundle", "ironwood", 419, _empty_sets(), [
        _phase("duplicate", "duplicate", sapling=[381], ironwood=_ironwood([381, 381], spends=False, outputs=True)),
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
    yield _sequence_case("nullifier-ironwood-disabled-ordinary-duplicate-continuation", "ironwood", 419, _empty_sets(), [
        _phase("first", "initial", sapling=[1701], ironwood=_ironwood([611], spends=False, outputs=True)),
        _phase("duplicate", "duplicate", sapling=[1702], ironwood=_ironwood([611], spends=False, outputs=True)),
        _phase("healthy", "continuation", sapling=[1703], ironwood=_ironwood([612], spends=False, outputs=True)),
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
    yield _sequence_case("nullifier-ironwood-disabled-ordinary-prior-state", "ironwood", 419, {
        "sprout": [], "sapling": [], "orchard": [], "ironwood": [731],
    }, [
        _phase("prior", "duplicate", sapling=[1711], ironwood=_ironwood([731], spends=False, outputs=True)),
        _phase("healthy", "continuation", sapling=[1712], ironwood=_ironwood([732], spends=False, outputs=True)),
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
    yield _sequence_case("nullifier-ironwood-disabled-ordinary-distinct-positive", "ironwood", 419, _empty_sets(), [
        _phase("first", "initial", sapling=[1811], ironwood=_ironwood([831], spends=False, outputs=True)),
        _phase("healthy", "continuation", sapling=[1812], ironwood=_ironwood([832], spends=False, outputs=True)),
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
    yield _sequence_case(IRONWOOD_CROSS_POOL, "cross-pool", 419, _empty_sets(), [
        _phase("shared", "positive", sapling=[1911], orchard=_orchard([921], spends=False, outputs=True),
               ironwood=_ironwood([921], spends=False, outputs=True)),
    ], obligation=NAMESPACE_OBLIGATION)
    yield _sequence_case("nullifier-ironwood-unavailable-before-nu63", "ironwood", 418, _empty_sets(), [
        _phase("pre-activation", "reject", sapling=[1921], ironwood=_ironwood([931], spends=False, outputs=True)),
    ])
    yield _ironwood_activation_worker_case("nullifier-ironwood-activation-independent-installation", {
        "sprout": [941], "sapling": [942], "orchard": [943], "ironwood": [],
    }, 945)


def _next_lcg(value: int) -> int:
    return (value * 6364136223846793005 + 1442695040888963407) % (1 << 64)


def _generated_case(seed: int, ordinal: int, state: int) -> Json:
    base = 10_000 + ordinal * 100 + state % 37
    parent_height = (419, 420, 421, 478)[(state >> 8) % 4]
    state_before = {
        "sprout": [base + 1],
        "sapling": [base + 2],
        "orchard": [base + 3],
        "ironwood": [base + 4],
    }
    mode = ("separate", "prior-duplicate", "intra-duplicate")[state % 3]
    if mode == "separate":
        shared = base + 10
        pool, obligation = "cross-pool", NAMESPACE_OBLIGATION
        phases = [_phase("shared", "positive", sapling=[base + 20],
                         orchard=_orchard([shared], spends=False, outputs=True),
                         ironwood=_ironwood([shared], spends=False, outputs=True))]
    elif mode == "prior-duplicate":
        pool, obligation = "ironwood", "rule:pool:ironwood-historical"
        phases = [_phase("prior", "duplicate", sapling=[base + 21],
                         ironwood=_ironwood([base + 4], spends=False, outputs=True)),
                  _phase("healthy", "continuation", sapling=[base + 22],
                         ironwood=_ironwood([base + 11], spends=False, outputs=True))]
    else:
        pool, obligation = "ironwood", "rule:pool:ironwood-historical"
        phases = [_phase("duplicate", "duplicate", sapling=[base + 23],
                         ironwood=_ironwood([base + 12, base + 12], spends=False, outputs=True))]
    case = _sequence_case(
        f"generated-nullifier-ironwood-{seed:016x}-{ordinal}", pool, parent_height, state_before, phases,
        obligation=obligation,
    )
    case["input"]["generator"] = {
        "name": IRONWOOD_GENERATED_FAMILY,
        "seed": seed,
        "ordinal": ordinal,
        "mode": mode,
        "parentHeight": parent_height,
    }
    return case


def iter_cases(*, seed: int, generated: int) -> Iterator[Json]:
    """Yield deterministic curated and independently varied Ironwood nullifier cases."""
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer")
    if isinstance(generated, bool) or not isinstance(generated, int) or not 0 <= generated <= MAX_GENERATED_CASES:
        raise ValueError(f"generated must be between 0 and {MAX_GENERATED_CASES}")
    seen: set[str] = set()
    for case in _curated_cases():
        if case["id"] in seen:
            raise ValueError(f"duplicate case id: {case['id']}")
        seen.add(case["id"])
        yield case
    state = seed
    for ordinal in range(generated):
        state = _next_lcg(state)
        case = _generated_case(seed, ordinal, state)
        if case["id"] in seen:
            raise ValueError(f"duplicate case id: {case['id']}")
        seen.add(case["id"])
        yield case
