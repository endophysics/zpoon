"""Independent consumers for the History MMR review evidence."""

import json
from pathlib import Path
import runpy
import sys


CASE_PREFIX = "history-case: "


def load_json(text: str) -> object:
    def unique(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError(f"duplicate JSON key: {key}")
            result[key] = value
        return result

    def invalid(constant):
        raise ValueError(f"invalid JSON constant: {constant}")

    return json.loads(text, object_pairs_hook=unique, parse_constant=invalid)


def require_exact(actual, expected, path):
    """JSON structural equality without Python's bool/int/float coercion."""
    if type(actual) is not type(expected):
        raise ValueError(f"{path}: expected {type(expected).__name__}, got {type(actual).__name__}")
    if isinstance(expected, dict):
        if actual.keys() != expected.keys():
            raise ValueError(f"{path}: wrong fields")
        for key, value in expected.items():
            require_exact(actual[key], value, f"{path}.{key}")
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            raise ValueError(f"{path}: wrong size")
        for i, (found, wanted) in enumerate(zip(actual, expected)):
            require_exact(found, wanted, f"{path}[{i}]")
    elif actual != expected:
        raise ValueError(f"{path}: wrong value")


def validate_cases(stdout: str, expected: list[dict]) -> list[dict]:
    """Require every case exactly once with its independently expected observation."""
    inventory = {row["id"]: row for row in expected}
    if not inventory or len(inventory) != len(expected):
        raise ValueError("empty or duplicate expected History case inventory")
    seen = {}
    for line in stdout.splitlines():
        if not line.startswith("history-case:"):
            continue
        if not line.startswith(CASE_PREFIX):
            raise ValueError("invalid History case framing")
        row = load_json(line[len(CASE_PREFIX):])
        if not isinstance(row, dict) or type(row.get("id")) is not str:
            raise ValueError("History case has no string id")
        case = row["id"]
        if case in seen:
            raise ValueError(f"duplicate History case: {case}")
        if case not in inventory:
            raise ValueError(f"unexpected History case: {case}")
        require_exact(row, inventory[case], case)
        seen[case] = row
    if missing := inventory.keys() - seen.keys():
        raise ValueError(f"missing History cases: {', '.join(sorted(missing))}")
    return [seen[case] for case in inventory]


def validate_timestamp_mutant(root: Path, observed: object) -> dict:
    # Load the same independent Python oracle used by the healthy component,
    # from the reviewed checkout, not from the isolated mutant directory.
    tests = root / "tests"
    sys.path.insert(0, str(tests))
    try:
        component = runpy.run_path(str(tests / "history_mmr_component.py"))
    finally:
        sys.path.pop(0)
    expected_run, validate = component["expected_run"], component["validate"]
    # expected_run also anchors these six healthy lanes to the frozen vectors.
    healthy = [expected_run(version, public) for version in (1, 2, 3) for public in (False, True)]
    validate(observed, minimum_time=True)

    def witness(rows):
        row, = (row for row in rows[0]["snapshots"] if row["leafCount"] == 11)
        require_exact([p["index"] for p in row["peaks"]], [14, 17, 18], "timestamp witness peak geometry")
        first_time = int.from_bytes(bytes.fromhex(row["peaks"][0]["entry"])[41:45], "little")
        return first_time, row["root"]

    healthy_time, healthy_root = witness(healthy)
    mutant_time, mutant_root = witness(observed)
    if (healthy_time, mutant_time) != (100, 93) or healthy_root == mutant_root:
        raise ValueError("the fully validated timestamp witness did not separate the constructions")
    return {"expectedFirstTime": healthy_time, "observedFirstTime": mutant_time,
            "expectedRoot": healthy_root, "observedRoot": mutant_root}


def _stage_cases():
    domain = b"ZcashHistory".hex() + "30f33754"
    carry = {"job": 7, "occurrence": 1, "stage": "historyCarry", "index": (4 << 32) + 2,
             "personalization": domain, "input": "aa" * 424}
    root = dict(carry, stage="historyRoot", index=6, input="11" * 32 + "bb" * 180)
    call = {"version": 2, "branch": 0x5437f330, "role": "carry", "start": 4,
            "leaves": 2, "message": "aa" * 424}

    def reply(request=carry, digest="11" * 32):
        return {"request": request, "digest": digest}

    first, final = reply(), reply(root, "22" * 32)

    def row(case, result, requests, exchanges, *, initial=call, job=7, phase=1, limit=64):
        return {"id": case, "result": result, "requests": requests, "exchanges": exchanges,
                "call": initial, "job": job, "phase": phase, "limit": limit}

    yield row("healthy", {"digest": "22" * 32}, [carry, root], [[first], [final]])
    yield {"id": "replay-extra-round", "result": {"error": "wrongCardinality"},
           "job": 7, "phase": 1, "trace": [[first], [final], [final]]}
    for case, error, response in (
        ("missing-reply", "wrongCardinality", []),
        ("extra-reply", "wrongCardinality", [first, first]),
        ("digest-width", "digestWidth", [reply(digest="11" * 31)]),
        ("transport-failure", "transportFailure", {"error": "transportFailure"}),
        ("malformed-reply", "malformedReply", {"error": "malformedReply"}),
    ):
        yield row(case, {"error": error}, [carry], [response])
    for case, patch in (
        ("foreign-job", {"job": 6}),
        ("wrong-phase", {"occurrence": 0}),
        ("wrong-role", {"stage": "historyBag"}),
        ("wrong-range", {"index": (4 << 32) + 3}),
        ("wrong-branch", {"personalization": b"ZcashHistory".hex() + "5510e7c8"}),
        ("wrong-bytes", {"input": "ab" * 424}),
        ("foreign-signing-ordinal", {"request": 0}),
        ("foreign-digest-version", {"version": 6}),
    ):
        yield row(case, {"error": "requestMismatch"}, [carry], [[reply(dict(carry, **patch))]])
    # Each request guard predicate has a distinct attempted input.
    for case, context in (
        ("request-range", {"initial": dict(call, start=(1 << 32) - 1)}),
        ("request-empty-range", {"initial": dict(call, leaves=0)}),
        ("request-width", {"initial": dict(call, message="aa" * 423)}),
        ("request-oversize", {"initial": dict(call, message="aa" * 489)}),
        ("request-phase", {"phase": 0}),
        ("request-job", {"job": 1 << 64}),
    ):
        yield row(case, {"error": "requestLimit"}, [], [], **context)
    yield row("round-limit", {"error": "roundLimit"}, [carry], [[reply(digest="01" * 32)]], limit=1)


STAGE_CASES = list(_stage_cases())
