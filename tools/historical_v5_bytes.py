"""Independent V5 / ZIP 225 byte-component qualification.

The fixture reader owns the raw source grammar.  This gate sends only original bytes
and cursor bounds to Lean and Zebra, then compares their complete observations without
allowing either observer to supply the other observer's inputs.
"""
from __future__ import annotations

from copy import deepcopy
import json
import os
from pathlib import Path
from typing import Any, Callable

from observations import identity, source_closure
from report_transport import array
from qualification import QualificationError, require, run_process
from v5_cases import parse_v5


Json = dict[str, Any]
GATE = "v5-nu5-component"
TARGET = "historical_v5_probe"
NATIVE_TARGET = "v5-zebra-observe"
IDENTITY_TARGET = "historical_legacy_identity_probe"
SHA_BACKEND = "sha256-batch"

# These are deliberately broader than the fixture-reader families.  The first ten
# are the mandatory section 7 matrix; the remaining families prove the observation
# lanes and controls that make those counts meaningful.
FAMILIES = {
    "v5-dispatch",
    "v5-presence",
    "v5-indexing",
    "v5-scalars",
    "v5-proof-length",
    "v5-counts-bounds",
    "v5-framing",
    "v5-mixed-blocks",
    "v5-identity-boundary",
    "v5-real-originals",
    "v5-lean-source-records",
    "v5-native-shared-domain",
    "v5-native-grounded-refusals",
    "v5-comparison-integrity",
    "v5-identity-literals",
    "v5-coupled-mutations",
    "v5-implementation-mutations",
}
SCOPE = (
    "independent bounded V5 source records compared with the public Lean V5 parser and pinned Zebra "
    "typed reader; raw syntax, typed-reader refusal, identity capability, and contextual admission remain distinct"
)

# Stable fixture families map to the mandatory matrix rather than to implementation
# module names.  Two independent fixture groups jointly exercise framing.
_CASE_FAMILIES = {
    "dispatch": "v5-dispatch",
    "presence": "v5-presence",
    "indexing": "v5-indexing",
    "order-association": "v5-indexing",
    "scalars": "v5-scalars",
    "proof-length": "v5-proof-length",
    "compactsize-bounds": "v5-counts-bounds",
    "budget": "v5-counts-bounds",
    "trailing": "v5-framing",
    "truncation-boundary": "v5-framing",
    "mixed-format-framing": "v5-mixed-blocks",
    "original-zebra-v5": "v5-real-originals",
}

# Only source-grounded typed-reader refusals are part of the native domain.
_NATIVE_REFUSALS = {
    "v5-scalars-reserved-orchard-flags": ("native", "orchard-flags"),
    "v5-scalars-unknown-branch": ("native", "unknown-branch-id"),
    "v5-scalars-sapling-int64-min": ("native", "money-range"),
    "v5-scalars-orchard-int64-max": ("native", "money-range"),
    "v5-orchard-proof-nu62-zero": ("native", "orchard-proof-length"),
    "v5-orchard-reserved-bit2-nu63": ("native", "orchard-flags"),
}


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")


def _unique_object(pairs: list[tuple[str, object]]) -> Json:
    result: Json = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def _no_constant(value: str) -> object:
    raise ValueError(f"non-finite JSON constant {value!r}")


def _strict_load(raw: str, label: str) -> object:
    try:
        return json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_no_constant)
    except ValueError as error:
        raise QualificationError(f"{label}: not strict JSON: {error}") from error


def _load_json(path: Path, label: str) -> object:
    try:
        return _strict_load(path.read_text(encoding="utf-8"), label)
    except (OSError, UnicodeError) as error:
        raise QualificationError(f"{label}: stdout is not strict JSON: {error}") from error


def _strict_equal(actual: object, expected: object, path: str = "$") -> None:
    """Compare JSON values without Python's bool-is-int or omitted-key loopholes."""
    if type(actual) is not type(expected) and not (array(actual) and array(expected)):
        raise QualificationError(f"{path}: JSON type differs ({type(actual).__name__} != {type(expected).__name__})")
    if isinstance(expected, dict):
        actual_keys, expected_keys = set(actual), set(expected)
        if actual_keys != expected_keys:
            raise QualificationError(f"{path}: JSON key set differs ({sorted(actual_keys ^ expected_keys)!r})")
        for key in expected:
            _strict_equal(actual[key], expected[key], f"{path}.{key}")
    elif array(expected):
        if len(actual) != len(expected):
            raise QualificationError(f"{path}: JSON array length differs ({len(actual)} != {len(expected)})")
        for index, (actual_item, expected_item) in enumerate(zip(actual, expected, strict=True)):
            _strict_equal(actual_item, expected_item, f"{path}[{index}]")
    elif actual != expected:
        raise QualificationError(f"{path}: JSON value differs")


def _strict_projection(record: Json, envelope: Json, path: str) -> Json:
    """Check every envelope field, retaining all other fields for exact comparison."""
    for key, expected in envelope.items():
        field = f"{path}.{key}"
        if key not in record:
            raise QualificationError(f"{field}: missing envelope field")
        _strict_equal(record[key], expected, field)
    return {key: value for key, value in record.items() if key not in envelope}


def _expect_refusal(action: Callable[[], None], label: str) -> str:
    try:
        action()
    except QualificationError as error:
        return str(error)
    raise QualificationError(f"{label}: comparator accepted a changed genuine observation")


def _typed_int(value: object, label: str) -> int:
    require(type(value) is int, f"{label}: expected JSON integer")
    return value


def _hex(value: object, label: str) -> str:
    require(type(value) is str and len(value) % 2 == 0 and all(character in "0123456789abcdef" for character in value),
            f"{label}: expected lowercase even-length hexadecimal")
    try:
        bytes.fromhex(value)
    except ValueError as error:
        raise QualificationError(f"{label}: invalid hexadecimal") from error
    return value


def _case_input(case: Json) -> tuple[bytes, int, int]:
    require(type(case.get("raw")) is bytes, f"{case.get('id')}: fixture raw bytes are absent")
    raw = case["raw"]
    supplied = case.get("input")
    require(isinstance(supplied, dict) and set(supplied) == {"sourceHex", "start", "limit"},
            f"{case.get('id')}: fixture input receipt key set differs")
    source_hex = _hex(supplied["sourceHex"], f"{case['id']}: sourceHex")
    start, limit = _typed_int(supplied["start"], f"{case['id']}: start"), _typed_int(supplied["limit"], f"{case['id']}: limit")
    require(source_hex == raw.hex() and 0 <= start <= limit <= len(raw),
            f"{case['id']}: fixture source bytes or interval differs")
    return raw, start, limit


def _validate_fixture(case: Json) -> None:
    identifier = case.get("id")
    require(type(identifier) is str and identifier, "V5 fixture lacks a stable ID")
    require(type(case.get("family")) is str and case["family"] in _CASE_FAMILIES,
            f"{identifier}: unsupported fixture family")
    raw, start, limit = _case_input(case)
    expected = case.get("expected")
    require(isinstance(expected, dict) and type(case.get("outcome")) is str,
            f"{identifier}: fixture expected record is absent")
    if case["outcome"] == "raw-rejected":
        require(set(expected) == {"classification", "rawError"} and expected["classification"] == "rejected"
                and type(expected["rawError"]) is str and expected["rawError"],
                f"{identifier}: raw rejection record differs")
        return
    require(case["outcome"] == "raw-accepted", f"{identifier}: unknown fixture outcome")
    required = {"classification", "prefix", "exact", "source", "nativeProjection"}
    if case["family"] == "budget":
        required.add("budget")
    require(set(expected) == required, f"{identifier}: accepted fixture key set differs")
    require(expected["classification"] in {"exact", "prefix", "trailing"},
            f"{identifier}: source classification differs")
    source = expected["source"]
    require(isinstance(source, dict) and source.get("start") == start and source.get("limit") == limit,
            f"{identifier}: source interval receipt differs")
    require(isinstance(source.get("source"), dict) and source["source"].get("location") == [start, source.get("stop")]
            and source["source"].get("wireHex") == raw[start:source.get("stop")].hex(),
            f"{identifier}: source bytes do not reconstruct the supplied interval")
    _typed_int(source.get("stop"), f"{identifier}: source stop")
    require(expected["prefix"] == {"outcome": "accepted", "stop": source["stop"]},
            f"{identifier}: prefix receipt differs")
    require(expected["exact"] == {"outcome": "accepted" if source["stop"] == limit else "rejected-trailing"},
            f"{identifier}: exact receipt differs")
    _strict_equal(expected["nativeProjection"], source.get("nativeProjection"), f"{identifier}.nativeProjection")
    native = case.get("native")
    if isinstance(native, dict) and native.get("expectation") == "success":
        require(native.get("transactionHex") == raw[start:source["stop"]].hex(),
                f"{identifier}: native-positive input is not the original source slice")
    if case["family"] == "budget":
        budget = case.get("budget")
        require(isinstance(budget, dict) and set(budget) == {"inputs", "outputs", "spends", "saplingOutputs", "actions",
                                                             "orchardProofBytes"}
                and all(type(item) is int and item >= 0 for item in budget.values())
                and expected["budget"] in ({"outcome": "accepted"}, {"outcome": "resource-refused"}),
                f"{identifier}: explicit budget record differs")


def _request(case: Json, mode: str, *, budget: Json | None = None) -> Json:
    raw, start, limit = _case_input(case)
    request: Json = {"id": case["id"], "mode": mode, "bytes": raw.hex(), "start": start, "limit": limit}
    if budget is not None:
        request["budget"] = budget
    return request


def _assert_request(request: Json, label: str) -> None:
    expected = {"id", "mode", "bytes", "start", "limit"}
    if "budget" in request:
        expected.add("budget")
    require(set(request) == expected and type(request["id"]) is str
            and request["mode"] in {"prefix", "exact", "block", "dispatch"},
            f"{label}: request key set differs")
    _hex(request["bytes"], f"{label}: request bytes")
    start, limit = _typed_int(request["start"], f"{label}: request start"), _typed_int(request["limit"], f"{label}: request limit")
    require(0 <= start <= limit <= len(bytes.fromhex(request["bytes"])), f"{label}: request interval differs")


def _run_batch(root: Path, output: Path, label: str, argv: list[str], requests: list[Json],
               commands: list[Json], artifacts: list[Json]) -> list[Json]:
    require(requests and len({request["id"] for request in requests}) == len(requests),
            f"{label}: requests are empty or have duplicate IDs")
    for request in requests:
        _assert_request(request, label)
    request_path = output / f"{label}.request.json"
    _dump(request_path, requests)
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=120, stdin=request_path)
    response = _load_json(Path(stdout), label)
    require(isinstance(response, list), f"{label}: response is not a JSON array")
    parsed_path = output / f"{label}.response.json"
    _dump(parsed_path, response)
    artifacts.extend((identity(request_path), identity(parsed_path)))
    commands[-1].update(executions=len(requests), scope=SCOPE, observationLevel="component")
    return response


def _accepted_lean(case: Json, response: Json) -> None:
    raw, start, limit = _case_input(case)
    expected = case["expected"]
    source = expected["source"]
    record = {
        "id": case["id"], "status": "ok", "start": start, "limit": limit, "stop": source["stop"],
        "serialized": raw[start:source["stop"]].hex(), "view": source,
    }
    _strict_equal(response, record, f"{case['id']}.lean")


def _lean_refusal(case: Json, response: Json, code: str, *, kind: str = "wire") -> None:
    _, start, limit = _case_input(case)
    _strict_equal(response, {"id": case["id"], "status": "refused", "start": start, "limit": limit,
                             "kind": kind, "code": code}, f"{case['id']}.lean")


def _lean_error_code(case: Json) -> str:
    error = case["expected"]["rawError"]
    if error == "truncated V5 version group ID":
        return "groupTruncated"
    if error.startswith("V5 parser was supplied a non-V5"):
        return "unsupported"
    if error.startswith("truncated "):
        return "truncated"
    if error.startswith("noncanonical "):
        return "nonCanonical"
    if error.endswith("count cannot fit the remaining source"):
        return "truncated"
    raise QualificationError(f"{case['id']}: no grounded Lean refusal code for reference error {error!r}")


def _validate_lean_batch(cases: list[Json], responses: list[Json], *, mode: str) -> list[Json]:
    require(len(responses) == len(cases), f"Lean {mode}: response count differs")
    expected_by_id = {case["id"]: case for case in cases}
    received = []
    for response in responses:
        require(isinstance(response, dict) and type(response.get("id")) is str, f"Lean {mode}: malformed response ID")
        identifier = response["id"]
        require(identifier in expected_by_id and identifier not in received, f"Lean {mode}: duplicate or unknown response ID {identifier!r}")
        received.append(identifier)
        case = expected_by_id[identifier]
        expected = case["expected"]
        if case["outcome"] == "raw-rejected":
            _lean_refusal(case, response, _lean_error_code(case))
        elif case["family"] == "budget" and expected["budget"]["outcome"] == "resource-refused":
            _lean_refusal(case, response, "budget", kind="resource")
        elif mode == "prefix":
            _accepted_lean(case, response)
        elif expected["exact"]["outcome"] == "accepted":
            _accepted_lean(case, response)
        else:
            _lean_refusal(case, response, "trailing")
    require(set(received) == set(expected_by_id), f"Lean {mode}: response IDs differ")
    return responses


def _validate_dispatch_batch(cases: list[Json], responses: list[Json]) -> None:
    by_id = {row["id"]: row for row in responses}
    require(len(by_id) == len(responses) and by_id.keys() == {row["id"] for row in cases},
            "shared V5 dispatch response IDs differ")
    for row in cases:
        identifier = row["id"]
        actual = by_id[identifier]
        selected = "v5" if row["outcome"] == "raw-accepted" else row["provenance"].get("dispatchExpected")
        if selected is not None:
            raw, start, limit = _case_input(row)
            body = {"index": 0, "classification": selected,
                    "location": [start, limit], "wireHex": raw[start:limit].hex(),
                    "v5": row["expected"]["source"] if selected == "v5" else None}
            _strict_equal(actual, {"id": identifier, "status": "ok", "start": start, "limit": limit,
                                   "stop": limit, "serialized": raw[start:limit].hex(), "view": body},
                          f"{identifier}.dispatch")
        else:
            _lean_refusal(row, actual, _lean_error_code(row))

def _block_request(case: Json) -> Json:
    raw, _, _ = _case_input(case)
    return {"id": case["id"], "mode": "block", "bytes": raw.hex(), "start": 0, "limit": len(raw)}


def _block_classification(wire: bytes) -> str:
    if len(wire) < 4:
        return "unsupported"
    word = int.from_bytes(wire[:4], "little")
    if word == 1:
        return "v1"
    if 2 <= word < 0x80000000:
        return "effective-v2"
    if len(wire) < 8:
        return "unsupported"
    group = int.from_bytes(wire[4:8], "little")
    return {
        (0x80000003, 0x03C48270): "v3",
        (0x80000004, 0x892F2085): "v4",
        (0x80000005, 0x26A7270A): "v5",
        (0x80000006, 0xD884B698): "v6",
    }.get((word, group), "unsupported")


def _block_v5_views(case: Json, records: list[Json], raw: bytes, identifier: str) -> dict[int, Json]:
    provenance = case.get("provenance")
    occurrences = case.get("v5Occurrences")
    require(isinstance(provenance, dict) and isinstance(occurrences, list),
            f"{identifier}: independent V5 occurrence provenance is absent")
    _strict_equal(provenance.get("transactionRecords"), records,
                  f"{identifier}.provenance.transactionRecords")
    _strict_equal(provenance.get("v5Occurrences"), occurrences,
                  f"{identifier}.provenance.v5Occurrences")
    v5_records = {record["index"]: record for record in records if record["classification"] == "v5"}
    require(v5_records and len(v5_records) == sum(record["classification"] == "v5" for record in records),
            f"{identifier}: V5 occurrence indices are not unique")
    views: dict[int, Json] = {}
    for occurrence in occurrences:
        require(isinstance(occurrence, dict) and set(occurrence) == {"index", "location", "wireHex", "source"},
                f"{identifier}: independent V5 occurrence key set differs")
        index = _typed_int(occurrence["index"], f"{identifier}: V5 occurrence index")
        location = occurrence["location"]
        wire_hex = _hex(occurrence["wireHex"], f"{identifier}: V5 occurrence wire bytes")
        require(isinstance(location, list) and len(location) == 2 and all(type(value) is int for value in location),
                f"{identifier}: V5 occurrence interval is not typed")
        start, stop = location
        record = v5_records.get(index)
        require(record is not None and record["location"] == location and record["wireHex"] == wire_hex
                and 0 <= start <= stop <= len(raw) and wire_hex == raw[start:stop].hex(),
                f"{identifier}: V5 occurrence does not bind its original transaction interval")
        source = occurrence["source"]
        require(isinstance(source, dict), f"{identifier}: V5 occurrence source view is absent")
        independent = parse_v5(raw, start, stop)
        require((independent["start"], independent["limit"], independent["stop"],
                 independent["source"]["location"], independent["source"]["wireHex"])
                == (start, stop, stop, [start, stop], wire_hex),
                f"{identifier}: independent V5 source view does not reconstruct the original occurrence")
        _strict_equal(source, independent, f"{identifier}.provenance.v5Occurrences[{index}].source")
        require(index not in views, f"{identifier}: duplicate independent V5 occurrence index")
        views[index] = independent
    require(set(views) == set(v5_records), f"{identifier}: V5 occurrence expectations differ from block records")
    return views


def _validate_block_batch(cases: list[Json], responses: list[Json]) -> list[Json]:
    require(len(responses) == len(cases), "Lean V5 block response count differs")
    expected_by_id = {case["id"]: case for case in cases}
    seen = set()
    for response in responses:
        require(isinstance(response, dict) and type(response.get("id")) is str,
                "Lean V5 block response lacks an ID")
        identifier = response["id"]
        require(identifier in expected_by_id and identifier not in seen,
                f"Lean V5 block duplicate or unknown response {identifier!r}")
        seen.add(identifier)
        case = expected_by_id[identifier]
        raw, _, _ = _case_input(case)
        records = case.get("blockTransactions")
        require(isinstance(records, list) and records,
                f"{identifier}: independent mixed-block transaction records are absent")
        checked_records = []
        for record in records:
            require(isinstance(record, dict) and set(record) == {"index", "classification", "location", "wireHex"},
                    f"{identifier}: independent block transaction record key set differs")
            index = _typed_int(record["index"], f"{identifier}: block transaction index")
            classification = record["classification"]
            location = record["location"]
            wire_hex = _hex(record["wireHex"], f"{identifier}: block transaction wire bytes")
            require(type(classification) is str and isinstance(location, list) and len(location) == 2
                    and all(type(value) is int for value in location),
                    f"{identifier}: independent block transaction receipt is not typed")
            start, stop = location
            wire = raw[start:stop] if 0 <= start <= stop <= len(raw) else b""
            require(0 <= start <= stop <= len(raw) and wire_hex == wire.hex()
                    and classification == _block_classification(wire),
                    f"{identifier}: independent block transaction receipt differs")
            require(index == len(checked_records), f"{identifier}: block transaction indices are not ordered")
            checked_records.append(record)
        v5_views = _block_v5_views(case, checked_records, raw, identifier)
        expected_transactions = [
            {**record, "v5": v5_views.get(record["index"])}
            for record in checked_records
        ]
        expected = {"id": identifier, "status": "ok", "start": 0, "limit": len(raw), "stop": len(raw),
                    "serialized": raw.hex(), "view": {"transactions": expected_transactions}}
        _strict_equal(response, expected, f"{identifier}.block")
    require(seen == set(expected_by_id), "Lean V5 block response IDs differ")
    return responses


def _rebase_v5_view(view: Json, target: Json) -> None:
    source_start, source_limit, source_stop = (_typed_int(view[key], f"V5 source {key}")
                                               for key in ("start", "limit", "stop"))
    target_start, target_limit, target_stop = (_typed_int(target[key], f"V5 target {key}")
                                               for key in ("start", "limit", "stop"))
    require(source_stop - source_start == target_stop - target_start and source_limit - source_start
            == target_limit - target_start, "V5 payload coordinate control requires equal source widths")
    delta = target_start - source_start

    def rebase(value: object) -> None:
        if isinstance(value, dict):
            for key, nested in value.items():
                if key == "location":
                    require(isinstance(nested, list) and len(nested) == 2
                            and all(type(item) is int for item in nested),
                            "V5 payload coordinate control found an untyped location")
                    value[key] = [nested[0] + delta, nested[1] + delta]
                else:
                    rebase(nested)
        elif isinstance(value, list):
            for nested in value:
                rebase(nested)

    rebase(view)
    view.update({"start": target_start, "limit": target_limit, "stop": target_stop})


def _block_association_controls(cases: list[Json], observations: list[Json]) -> list[Json]:
    """Run declared cross-occurrence poisons against accepted block observations."""
    _validate_block_batch(cases, observations)
    by_id = {observation["id"]: observation for observation in observations}
    checked = []
    supported = {
        "v5-occurrence-copied-view",
        "v5-occurrence-substituted-payload-corrected-coordinates",
        "v5-occurrence-swapped-views",
        "v5-occurrence-missing-index",
        "v5-occurrence-duplicated-index",
        "v5-occurrence-enclosing-raw-byte",
    }
    for case in cases:
        declarations = case.get("blockControls")
        require(isinstance(declarations, list), f"{case['id']}: block comparator controls are absent")
        if not declarations:
            continue
        require(all(isinstance(control, dict) and set(control) == {"id", "outcome"}
                    and control.get("id") in supported and control.get("outcome") == "comparisonMismatch"
                    for control in declarations),
                f"{case['id']}: block comparator control declaration differs")
        observed = by_id[case["id"]]
        transactions = observed["view"]["transactions"]
        positions = {transaction["index"]: position for position, transaction in enumerate(transactions)}
        v5_indices = [record["index"] for record in case["blockTransactions"]
                      if record["classification"] == "v5"]
        require(len(v5_indices) >= 2 and all(index in positions for index in v5_indices),
                f"{case['id']}: block comparator controls lack V5 occurrences")
        left_index, right_index = v5_indices[:2]
        left_position, right_position = positions[left_index], positions[right_index]
        require(transactions[left_position]["v5"] != transactions[right_position]["v5"],
                f"{case['id']}: block comparator controls need distinguishable V5 views")

        def record(identifier: str, mutate: Callable[[Json], None]) -> None:
            changed = deepcopy(observed)
            mutate(changed)
            checked.append({"id": identifier, "case": case["id"], "outcome": "comparisonMismatch",
                            "diagnostic": _expect_refusal(
                                lambda: _validate_block_batch([case], [changed]), identifier)})

        for control in declarations:
            identifier = control["id"]
            if identifier == "v5-occurrence-copied-view":
                record(identifier, lambda changed: changed["view"]["transactions"][right_position].__setitem__(
                    "v5", deepcopy(changed["view"]["transactions"][left_position]["v5"])))
            elif identifier == "v5-occurrence-substituted-payload-corrected-coordinates":
                def substitute_payload(changed: Json) -> None:
                    replacement = deepcopy(changed["view"]["transactions"][left_position]["v5"])
                    _rebase_v5_view(replacement, changed["view"]["transactions"][right_position]["v5"])
                    changed["view"]["transactions"][right_position]["v5"] = replacement
                record(identifier, substitute_payload)
            elif identifier == "v5-occurrence-swapped-views":
                def swap_views(changed: Json) -> None:
                    left = changed["view"]["transactions"][left_position]
                    right = changed["view"]["transactions"][right_position]
                    left["v5"], right["v5"] = right["v5"], left["v5"]
                record(identifier, swap_views)
            elif identifier == "v5-occurrence-missing-index":
                record(identifier, lambda changed: changed["view"]["transactions"].pop(right_position))
            elif identifier == "v5-occurrence-duplicated-index":
                record(identifier, lambda changed: changed["view"]["transactions"][right_position].__setitem__(
                    "index", left_index))
            else:
                record(identifier, lambda changed: changed.__setitem__(
                    "serialized", ("0" if changed["serialized"][0] != "0" else "1") + changed["serialized"][1:]))
    return checked


def _native_expected_fields(projection: Json) -> Json:
    require(set(projection) == {"versionWord", "groupId", "branchId", "lockTime", "expiryHeight", "inputs",
                                "outputs", "sapling", "orchard"}, "native projection key set differs")
    return {
        "versionWord": projection["versionWord"], "groupId": projection["groupId"], "branchId": projection["branchId"],
        "lockTime": projection["lockTime"], "expiryHeight": projection["expiryHeight"],
        "transparentInputs": projection["inputs"], "transparentOutputs": projection["outputs"],
        "sapling": projection["sapling"], "orchard": projection["orchard"],
    }


def _validate_native_batch(cases: list[Json], responses: list[Json]) -> list[Json]:
    require(len(responses) == len(cases), "Zebra V5 response count differs")
    expected_by_id = {case["id"]: case for case in cases}
    seen = set()
    observations = []
    for response in responses:
        require(isinstance(response, dict) and type(response.get("id")) is str, "Zebra V5 response lacks an ID")
        identifier = response["id"]
        require(identifier in expected_by_id and identifier not in seen, f"Zebra V5 duplicate or unknown response {identifier!r}")
        seen.add(identifier)
        case = expected_by_id[identifier]
        raw, start, limit = _case_input(case)
        native = case["native"]
        require(isinstance(native, dict), f"{identifier}: native case lacks a grounded disposition")
        if native["expectation"] == "success":
            expected = {"id": identifier, "status": "ok", "start": start, "limit": limit,
                        "stop": case["expected"]["source"]["stop"],
                        "serialized": raw[start:case["expected"]["source"]["stop"]].hex(),
                        "fields": _native_expected_fields(case["expected"]["nativeProjection"])}
            _strict_equal(response, expected, f"{identifier}.zebra")
        else:
            require(native["expectation"] == "refused" and identifier in _NATIVE_REFUSALS
                    and type(native.get("basis")) is str and type(native.get("source")) is str,
                    f"{identifier}: native refusal is not source-grounded")
            kind, code = _NATIVE_REFUSALS[identifier]
            _strict_equal(response, {"id": identifier, "status": "refused", "start": start, "limit": limit,
                                     "kind": kind, "code": code}, f"{identifier}.zebra")
        observations.append({"case": identifier, "request": _request(case, native.get("mode", "exact")),
                             "response": response, "disposition": native["expectation"],
                             "basis": native["basis"], "source": native.get("source")})
    require(seen == set(expected_by_id), "Zebra V5 response IDs differ")
    return observations


def _integrity_controls(lean_case: Json, lean_response: Json, cases: list[Json], batch: list[Json]) -> list[Json]:
    """Mutate observed, successful records and execute the real comparator path."""
    controls = []

    def record(identifier: str, mutate: Callable[[Json], None], validator: Callable[[Json], None]) -> None:
        changed = deepcopy(lean_response)
        mutate(changed)
        diagnostic = _expect_refusal(lambda: validator(changed), identifier)
        controls.append({"id": identifier, "case": lean_case["id"], "outcome": "comparisonMismatch",
                         "diagnostic": diagnostic})

    record("source-wire", lambda row: row["view"]["source"].__setitem__("wireHex",
           ("0" if row["view"]["source"]["wireHex"][0] != "0" else "1") + row["view"]["source"]["wireHex"][1:]),
           lambda row: _accepted_lean(lean_case, row))
    record("consumed-extent", lambda row: row.__setitem__("stop", row["stop"] - 1),
           lambda row: _accepted_lean(lean_case, row))
    record("scalar", lambda row: row["view"]["lockTime"].__setitem__("value", row["view"]["lockTime"]["value"] + 1),
           lambda row: _accepted_lean(lean_case, row))
    record("source-index", lambda row: row["view"]["sapling"]["spends"][0].__setitem__(
        "index", row["view"]["sapling"]["spends"][0]["index"] + 1), lambda row: _accepted_lean(lean_case, row))
    record("opaque-wire", lambda row: row["view"]["sapling"]["spends"][0]["proof"].__setitem__(
        "wireHex", ("0" if row["view"]["sapling"]["spends"][0]["proof"]["wireHex"][0] != "0" else "1")
        + row["view"]["sapling"]["spends"][0]["proof"]["wireHex"][1:]), lambda row: _accepted_lean(lean_case, row))
    record("presence", lambda row: row["view"]["sapling"].__setitem__("valueBalance", None),
           lambda row: _accepted_lean(lean_case, row))
    record("raw-flags", lambda row: row["view"]["orchard"]["flags"].__setitem__(
        "value", row["view"]["orchard"]["flags"]["value"] ^ 1), lambda row: _accepted_lean(lean_case, row))
    record("boolean-for-integer", lambda row: row["view"]["versionWord"].__setitem__("value", True),
           lambda row: _accepted_lean(lean_case, row))
    record("missing-key", lambda row: row["view"].pop("trailing"), lambda row: _accepted_lean(lean_case, row))

    require(batch, "V5 complete prefix batch missing from comparator controls")
    for name, rows in (("missing-id", batch[1:]), ("duplicate-id", [batch[0], batch[0], *batch[2:]])):
        controls.append({"id": name, "case": lean_case["id"], "outcome": "comparisonMismatch",
                         "diagnostic": _expect_refusal(lambda: _validate_lean_batch(cases, rows, mode="prefix"),
                                                         name)})
    raw = json.dumps(lean_response, separators=(",", ":"))
    duplicated_key = raw.replace('"id":', '"id":"changed","id":', 1)
    controls.append({"id": "duplicate-key", "case": lean_case["id"], "outcome": "comparisonMismatch",
                     "diagnostic": _expect_refusal(lambda: _strict_load(duplicated_key, "duplicate-key"),
                                                     "duplicate-key")})
    return controls


def _association_controls(cases: list[Json], observations: list[Json]) -> list[Json]:
    by_id = {response["id"]: response for response in observations}
    checked = []
    for case in cases:
        for control in case["negativeRecords"]:
            # The physical-layout counterexamples are tested as executable mutants,
            # not counted as successful comparisons of complete typed records.
            if control["kind"] == "layout-disagreement":
                continue
            poisoned = {**case, "expected": {**case["expected"], "source": control["record"]}}
            observed = by_id[case["id"]]
            diagnostic = _expect_refusal(lambda: _accepted_lean(poisoned, observed), control["id"])
            checked.append({"id": control["id"], "case": case["id"], "outcome": "comparisonMismatch",
                            "diagnostic": diagnostic})
    return checked

def _native_integrity_controls(case: Json, response: Json) -> list[Json]:
    require(case["native"]["expectation"] == "success", "native integrity needs a genuine positive observation")
    controls = []
    for identifier, mutate in (
        ("false-native-outcome", lambda row: row.__setitem__("status", "refused")),
        ("native-serialized-source", lambda row: row.__setitem__(
            "serialized", ("0" if row["serialized"][0] != "0" else "1") + row["serialized"][1:])),
    ):
        changed = deepcopy(response)
        mutate(changed)
        controls.append({"id": identifier, "case": case["id"], "outcome": "comparisonMismatch",
                         "diagnostic": _expect_refusal(lambda: _validate_native_batch([case], [changed]), identifier)})
    return controls


def _assert_bound(path: Path, expected: Json, *, executable: bool) -> None:
    _strict_equal(identity(path, executable=executable), expected, f"identity({path.name})")


def _assert_source_closure(root: Path, expected: str) -> None:
    require(source_closure(root) == expected, "V5 source closure changed while qualification ran")


def _binding_integrity_controls(root: Path, executable: Path, bound: Json, closure: str) -> list[Json]:
    changed_identity = deepcopy(bound)
    changed_identity["sha256"] = "00" * 32
    changed_closure = "00" * 32
    return [
        {"id": "executable-identity", "outcome": "comparisonMismatch",
         "diagnostic": _expect_refusal(lambda: _assert_bound(executable, changed_identity, executable=True),
                                        "executable-identity")},
        {"id": "source-closure", "outcome": "comparisonMismatch",
         "diagnostic": _expect_refusal(lambda: _assert_source_closure(root, changed_closure), "source-closure")},
    ]


def _identity_controls(root: Path, output: Path, identity_probe: Path, sha_backend: Path, mixed: list[Json],
                       commands: list[Json], artifacts: list[Json]) -> list[Json]:
    require(mixed, "identity boundary lacks a mixed V5 block")
    expected = {"status": "refused", "kind": "identity", "code": "unsupportedIdentity", "trace": []}
    observations = []
    for index, case in enumerate(mixed):
        raw, _, _ = _case_input(case)
        request = {"job": 90_000 + index, "kind": "block", "bytes": raw.hex()}
        request_path = output / f"pre-v5-identity-{index}.request.json"
        _dump(request_path, request)
        label = f"pre-v5-identity-{index}"
        _, stdout, _ = run_process(root, output, label, [str(identity_probe), str(sha_backend)], commands,
                                    timeout=120, stdin=request_path)
        response = _load_json(Path(stdout), label)
        _strict_equal(response, expected, label)
        response_path = output / f"pre-v5-identity-{index}.response.json"
        _dump(response_path, response)
        artifacts.extend((identity(request_path), identity(response_path)))
        artifacts.extend(commands[-1][stream] for stream in ("stdout", "stderr"))
        commands[-1].update(executions=1, scope=SCOPE, observationLevel="identity-boundary")
        observations.append({"case": case["id"], "request": request, "response": response})
    return observations


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    """Bind the independent reader's vectors and the pinned Zebra dependency locks.

    This component is parameter-free; its raw-byte evidence does not read either
    historical archive.  The uniform signature keeps the component-gate interface.
    """
    import v5_cases as fixed

    del assets, archives
    return fixed.input_identities(root)


def run(root: Path, output: Path, arguments) -> tuple[dict, list, list]:
    worker = root / "lean/.lake/build/bin" / TARGET
    zebra = Path(arguments.zebra_v5)
    sha_backend = Path(arguments.sha_backend)
    identity_probe = root / "lean/.lake/build/bin" / IDENTITY_TARGET
    import v5_cases as fixed

    frozen = input_identities(root, None, None)
    worker_id = identity(worker, executable=True)
    zebra_id = identity(zebra, executable=True)
    sha_id = identity(sha_backend, executable=True)
    identity_id = identity(identity_probe, executable=True)
    before_source = source_closure(root)
    fixtures = fixed.cases(root)
    require(fixtures and len({case.get("id") for case in fixtures}) == len(fixtures),
            "V5 fixture corpus is empty or has duplicate IDs")
    for case in fixtures:
        _validate_fixture(case)

    families = {family: 0 for family in FAMILIES}
    commands: list[Json] = []
    artifacts: list[Json] = []
    for case in fixtures:
        families[_CASE_FAMILIES[case["family"]]] += 1

    lake = os.environ.get("ZPOON_LAKE", "lake")
    run_process(root / "lean", output, "ordinary-v5-identity-literals",
                [lake, "build", "Tests.WirePreV5IdentityDomain"], commands, timeout=120)
    artifacts.extend(commands[-1][stream] for stream in ("stdout", "stderr"))
    commands[-1].update(executions=1, scope=SCOPE, observationLevel="ordinary")
    families["v5-identity-literals"] += 1

    prefix_cases = fixtures
    prefix_requests = [_request(case, "prefix", budget=(case.get("budget") if case["family"] == "budget" else None))
                       for case in prefix_cases]
    prefix_responses = _run_batch(root, output, "lean-v5-prefix", [str(worker)], prefix_requests, commands, artifacts)
    _validate_lean_batch(prefix_cases, prefix_responses, mode="prefix")
    by_id = {row["id"]: row for row in prefix_responses}
    _strict_equal(by_id["v5-same-source-replaced-surroundings"]["view"],
                  by_id["v5-nonzero-start-bounded-prefix"]["view"], "V5 locality across changed surroundings")
    families["v5-lean-source-records"] += sum(row["status"] == "ok" for row in prefix_responses)

    exact_cases = [case for case in fixtures if case["outcome"] == "raw-accepted"]
    exact_requests = [_request(case, "exact", budget=(case.get("budget") if case["family"] == "budget" else None))
                      for case in exact_cases]
    exact_responses = _run_batch(root, output, "lean-v5-exact", [str(worker)], exact_requests, commands, artifacts)
    _validate_lean_batch(exact_cases, exact_responses, mode="exact")
    families["v5-lean-source-records"] += sum(row["status"] == "ok" for row in exact_responses)

    dispatch_cases = [case for case in fixtures if case["family"] == "dispatch"
                      or case["id"] == "v5-presence-all-absent"]
    dispatch = _run_batch(root, output, "lean-v5-shared-dispatch", [str(worker)],
                          [_request(case, "dispatch") for case in dispatch_cases], commands, artifacts)
    _validate_dispatch_batch(dispatch_cases, dispatch)

    mixed = [case for case in fixtures if case["family"] == "mixed-format-framing"]
    required_block_controls = {
        "v5-occurrence-copied-view", "v5-occurrence-substituted-payload-corrected-coordinates",
        "v5-occurrence-swapped-views", "v5-occurrence-missing-index",
        "v5-occurrence-duplicated-index", "v5-occurrence-enclosing-raw-byte",
    }
    multi_v5 = [case for case in mixed if len(case.get("v5Occurrences", [])) >= 2]
    classifications = {record["classification"] for case in mixed for record in case.get("blockTransactions", [])}
    declared_block_controls = {
        control["id"] for case in multi_v5 for control in case.get("blockControls", [])
        if isinstance(control, dict) and control.get("outcome") == "comparisonMismatch"
    }
    require(multi_v5 and {"v1", "effective-v2", "v3", "v4", "v5"} <= classifications
            and any(record["classification"] == "v4" for case in mixed for record in case["blockTransactions"])
            and {case["provenance"]["v5Index"] for case in mixed} >= {0, 1, 2}
            and required_block_controls <= declared_block_controls,
            "V5 mixed-block corpus lacks required neighbor, multiple-occurrence, or comparator control coverage")
    block_responses = _run_batch(root, output, "lean-v5-mixed-blocks", [str(worker)],
                                 [_block_request(case) for case in mixed], commands, artifacts)
    _validate_block_batch(mixed, block_responses)
    mixed_controls = _block_association_controls(mixed, block_responses)
    require(required_block_controls <= {control["id"] for control in mixed_controls},
            "V5 mixed-block comparator omitted a required cross-occurrence control")
    mixed_coverage = [
        {"case": case["id"], "classifications": [record["classification"] for record in case["blockTransactions"]],
         "v5Occurrences": [{"index": occurrence["index"], "location": occurrence["location"],
                            "wireHex": occurrence["wireHex"]} for occurrence in case["v5Occurrences"]],
         "controls": [control["id"] for control in case["blockControls"]]}
        for case in mixed
    ]
    families["v5-lean-source-records"] += len(mixed)

    native_cases = [case for case in fixtures if isinstance(case.get("native"), dict)]
    native_requests = [_request(case, case["native"].get("mode", "exact")) for case in native_cases]
    native_responses = _run_batch(root, output, "zebra-v5-observe", [str(zebra)], native_requests, commands, artifacts)
    native = _validate_native_batch(native_cases, native_responses)
    families["v5-native-shared-domain"] += sum(row["disposition"] == "success" for row in native)
    families["v5-native-grounded-refusals"] += sum(row["disposition"] == "refused" for row in native)
    trailing = next(case for case in native_cases if case["id"] == "v5-prefix-preserves-selected-trailing")
    trailing_response, = _run_batch(root, output, "zebra-v5-exact-trailing", [str(zebra)],
                                    [_request(trailing, "exact")], commands, artifacts)
    _, start, limit = _case_input(trailing)
    _strict_equal(trailing_response, {"id": trailing["id"], "status": "refused", "start": start,
                                     "limit": limit, "stop": trailing["expected"]["source"]["stop"],
                                     "kind": "trailing", "code": "bytes-remaining"}, "Zebra exact trailing")
    native.append({"case": trailing["id"], "request": _request(trailing, "exact"),
                   "response": trailing_response, "disposition": "trailing"})
    native_positive = next(case for case in native_cases if case["native"]["expectation"] == "success")
    native_positive_response = next(row["response"] for row in native if row["case"] == native_positive["id"])

    rich = next((case for case, response in zip(prefix_cases, prefix_responses, strict=True)
                 if case["outcome"] == "raw-accepted" and case["expected"]["source"]["sapling"]["spends"]
                 and case["expected"]["source"]["orchard"]["actions"]), None)
    require(rich is not None, "V5 source corpus lacks a genuine multi-bundle comparison observation")
    rich_response = next(response for response in prefix_responses if response.get("id") == rich["id"])
    controls = _integrity_controls(rich, rich_response, prefix_cases, prefix_responses)
    controls.extend(_native_integrity_controls(native_positive, native_positive_response))
    controls.extend(_association_controls(prefix_cases, prefix_responses))
    controls.extend(mixed_controls)
    controls.extend(_binding_integrity_controls(root, worker, worker_id, before_source))
    families["v5-comparison-integrity"] += len(controls)

    identities = _identity_controls(root, output, identity_probe, sha_backend, mixed, commands, artifacts)
    families["v5-identity-boundary"] += len(identities)

    # The mutation owner deliberately imports only here: an import-time optional
    # dependency could make a required final-campaign family silently disappear.
    from v5_wire_mutations import EXPERIMENTS, IMPLEMENTATION_EXPERIMENTS, run as run_mutations
    mutation_rows, mutation_artifacts = run_mutations(root, output / "mutations")
    coupled_ids = set(EXPERIMENTS)
    implementation_ids = set(IMPLEMENTATION_EXPERIMENTS)
    require(coupled_ids == {"branch-lock-fields-swapped", "sapling-spend-output-proofs-associated-backwards"}
            and implementation_ids == {
                "normalize-embedded-branch", "interleave-sapling-spend-authorization",
                "spurious-sapling-authorization-count", "repeat-physical-shared-anchor",
                "reverse-same-width-spend-proofs", "drop-sapling-output-only-tail",
                "hide-present-zero-sapling-balance", "replace-orchard-proof-prefix-with-formula",
                "normalize-orchard-reserved-flags", "issue-sha-requests-before-identity-domain-check",
                "project-different-anchor-at-later-spend", "omit-disabled-orchard-actions",
                "grant-v6-cross-address-to-v5-reserved-bit", "consume-following-transaction-as-conditional-tail",
            } and isinstance(mutation_rows, list) and len(mutation_rows) == len(coupled_ids | implementation_ids)
            and {row.get("id") for row in mutation_rows if isinstance(row, dict)} == coupled_ids | implementation_ids,
            "V5 wire mutation campaign omitted a mandatory named semantic experiment")
    for row in mutation_rows:
        require(isinstance(row, dict) and set(row) == {"id", "class", "outcome", "diagnostics", "witness",
                                                       "patch", "compiler", "compiledModules", "commands",
                                                       "rebuildModules", "modules"}
                and row["id"] in coupled_ids | implementation_ids and row["outcome"] == "semantic-mismatch"
                and isinstance(row["diagnostics"], list) and row["diagnostics"]
                and row["class"] == ("coupled-source-execution" if row["id"] in coupled_ids else "implementation-only"),
                "V5 wire mutation result shape or semantic outcome differs")
        modules = row["modules"]
        require(type(modules) is list and type(row["rebuildModules"]) is list and
                all(type(module) is dict and set(module) == {"module", "source", "olean", "companions"} and
                    type(module["module"]) is str and type(module["companions"]) is dict for module in modules) and
                type(row["compiledModules"]) is int and
                row["compiledModules"] == len(modules) == len(row["rebuildModules"]) and
                sorted(module["module"] for module in modules) == row["rebuildModules"] and
                all(artifact in mutation_artifacts for module in modules
                    for artifact in (module["source"], module["olean"], *module["companions"].values())),
                "V5 wire mutation compiled source or companion inventory differs")
    families["v5-coupled-mutations"] += len(coupled_ids)
    families["v5-implementation-mutations"] += len(implementation_ids)
    artifacts.extend(mutation_artifacts)

    after_source = source_closure(root)
    _assert_source_closure(root, before_source)
    for pinned in frozen:
        _assert_bound(Path(pinned["path"]), pinned, executable=False)
    for pinned in (worker_id, zebra_id, sha_id, identity_id):
        _assert_bound(Path(pinned["path"]), pinned, executable=True)
    require(all(type(count) is int and count > 0 for count in families.values()),
            "V5 component omitted a mandatory positive qualification family")

    comparison = output / "v5-nu5-component-comparison.json"
    _dump(comparison, {
        "schemaVersion": 1, "gate": GATE, "scope": SCOPE, "sourceClosure": {"before": before_source, "after": after_source},
        "boundInputs": frozen, "executables": [worker_id, zebra_id, sha_id, identity_id],
        "families": families, "lean": {"prefix": prefix_responses, "exact": exact_responses,
                                       "mixedBlocks": block_responses, "dispatch": dispatch},
        "mixedBlockCoverage": mixed_coverage,
        "native": native, "identity": identities, "comparisonControls": controls, "mutations": mutation_rows,
    })
    artifacts.append(identity(comparison))
    return families, commands, artifacts
