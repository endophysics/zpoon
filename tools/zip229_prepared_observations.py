"""Compare actual prepared use-site receipts against an independent block reader."""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import re
from typing import Any

from historical_v5_bytes import _dump, _strict_equal
from observations import identity
from qualification import require
import v6_reference
import zip229_reference

Json = dict[str, Any]

# Frozen source markers and signing-request IDs, independent of the Lean test
# fixture, source-use selector and staged scope encoder.
_ROLES = {
    "sapling-spend": ("sapling", "spends", (0x51, 0x52), (0x55, 0x57), (1, 13)),
    "orchard-action": ("orchard", "actions", (0x61, 0x63), (0x65, 0x67), (5, 17)),
    "ironwood-action": ("ironwood", "actions", (0x71, 0x73), (0x75, 0x77), (9, 21)),
}
_SUFFIXES = ("0", "1", "missing", "absent")


def _block(source_hex: str) -> list[Json]:
    require(isinstance(source_hex, str), "prepared indexed block source is not hex")
    result = v6_reference.observe({"id": "zip229-prepared-indexed-block", "mode": "block",
                                   "bytes": source_hex, "start": 0, "limit": len(source_hex) // 2})
    require(result["status"] == "ok", "prepared indexed block must decode exactly")
    rows = result["view"]["transactions"]
    require([row["classification"] for row in rows] == ["v6", "v6", "v6"],
            "prepared indexed fixture must retain three V6 occurrences")
    raw = bytes.fromhex(source_hex)
    projections = [zip229_reference.parse(raw, *row["location"]) for row in rows]
    require([zip229_reference.classification(tx) for tx in projections] == ["coinbase", "ordinary", "ordinary"]
            and [len(tx.inputs) for tx in projections] == [1, 1, 2]
            and [len(tx.outputs) for tx in projections] == [1, 2, 1],
            "prepared indexed fixture lost its ordinary predecessor and selected contexts")
    return rows


def compare(issued: Json) -> list[Json]:
    require(type(issued) is dict and issued.keys() == {"sourceHex", "cases"}, "prepared indexed result shape")
    block = _block(issued["sourceHex"])
    predecessor, selected = block[1]["v6"], block[2]["v6"]
    rows = issued["cases"]
    expected_ids = {f"zip229-indexed-{role}-{suffix}" for role in _ROLES for suffix in _SUFFIXES}
    require(type(rows) is list and all(type(row) is dict and type(row.get("id")) is str for row in rows)
            and len(rows) == len(expected_ids) and {row["id"] for row in rows} == expected_ids,
            "prepared indexed case inventory differs")
    by_id = {row["id"]: row for row in rows}
    spans: set[tuple[int, int]] = set()
    digests: set[str] = set()
    compared = []
    for role, (pool, field, effect_markers, signature_markers, requests) in _ROLES.items():
        items = selected[pool][field]
        require(len(items) == 2, f"{role}: selected occurrence does not have exactly two items")
        require(not predecessor[pool][field], f"{role}: absent use must select an empty component")
        for ordinal, item in enumerate(items):
            start, stop = item["location"]
            require(item["wireHex"] == bytes((effect_markers[ordinal],)).hex() * (stop - start),
                    f"{role}: distinct frozen ordinal {ordinal} effect bytes differ")
            signature = item["spendAuthSig"]
            start, stop = signature["location"]
            require(selected["start"] <= start < stop <= selected["stop"] and stop - start == 64
                    and signature["wireHex"] == bytes((signature_markers[ordinal],)).hex() * 64
                    and (start, stop) not in spans, f"{role}: frozen ordinal {ordinal} signature bytes differ")
            spans.add((start, stop))
        for suffix, index in zip(_SUFFIXES, (0, 1, 2, 0), strict=True):
            identifier = f"zip229-indexed-{role}-{suffix}"
            row = by_id[identifier]
            occurrence = 1 if suffix == "absent" else 2
            request = {"job": 229, "occurrence": occurrence, "version": 6, "role": role, "index": index}
            output = None
            if suffix in ("0", "1"):
                observed = row.get("observed")
                digest = observed.get("digest") if type(observed) is dict else None
                require(type(digest) is str and re.fullmatch(r"[0-9a-f]{64}", digest) is not None,
                        f"{identifier}: missing 32-byte prepared digest")
                digests.add(digest)
                signature = items[index]["spendAuthSig"]
                start, stop = signature["location"]
                output = {"span": {"start": start, "stop": stop, "wireHex": signature["wireHex"]},
                          "scope": {"job": 229, "occurrence": occurrence, "version": 6,
                                    "index": index, "request": requests[index]}, "digest": digest}
            outcome = "accepted" if output is not None else "missing-authorization"
            _strict_equal(row, {"id": identifier, "request": request, "outcome": outcome, "observed": output},
                          identifier)
            compared.append({**row, "sourceInterval": block[occurrence]["location"]})
    require(len(digests) == 1, "prepared indexed uses did not share the common shielded digest")
    return compared


def challenge(issued: Json, output: Path, artifacts: list[Json]) -> list[Json]:
    """Change a successful captured exchange without claiming the worker issued it."""
    controls = []

    def refuses(name: str, candidate: Json, boundary: str) -> None:
        require(candidate != issued, f"unchanged indexed-use poison {name}")
        path = output / f"zip229-poison-{name}.json"
        _dump(path, candidate)
        captured = identity(path)
        artifacts.append(captured)
        try:
            compare(candidate)
        except ValueError as error:
            detail = str(error)
        else:
            raise ValueError(f"prepared indexed-use poison {name} accepted")
        require(boundary in detail, f"{name}: rejected at the wrong boundary: {detail}")
        controls.append({"id": f"zip229-evidence-{name}", "outcome": "rejected",
                         "diagnostic": detail, "candidate": captured})

    # These are separately well-formed V6 block sources, not malformed JSON or
    # impossible cardinalities. Keep the same asserted case IDs and receipts.
    raw = bytearray.fromhex(issued["sourceHex"])
    sapling = _block(issued["sourceHex"])[2]["v6"]["sapling"]
    first, second = sapling["spends"]
    one = bytearray(raw)
    for start, stop in (second["spendAuthSig"]["location"], second["proof"]["location"], second["location"]):
        del one[start:stop]
    start, stop = sapling["spendCount"]["location"]
    one[start:stop] = b"\x01"
    refuses("prepared-one-item-same-id", dict(issued, sourceHex=one.hex()), "does not have exactly two items")

    for field in (None, "proof", "spendAuthSig"):
        start, stop = (second if field is None else second[field])["location"]
        raw[start:stop] = bytes.fromhex((first if field is None else first[field])["wireHex"])
    refuses("prepared-duplicate-item-same-id", dict(issued, sourceHex=raw.hex()), "ordinal 1 effect bytes differ")

    for role in _ROLES:
        candidate = deepcopy(issued)
        rows = {row["id"]: row for row in candidate["cases"]}
        zero, one = (rows[f"zip229-indexed-{role}-{index}"] for index in (0, 1))
        one["request"]["index"] = 0
        refuses(f"prepared-{role}-wrong-ordinal", candidate, f"{one['id']}.request.index")
        one["request"]["index"] = 1
        one["observed"]["scope"] = zero["observed"]["scope"]
        refuses(f"prepared-{role}-wrong-scope", candidate, f"{one['id']}.observed.scope.index")
        one["observed"]["scope"] = next(row["observed"]["scope"] for row in issued["cases"] if row["id"] == one["id"])
        one["observed"]["span"] = zero["observed"]["span"]
        refuses(f"prepared-{role}-wrong-span", candidate, f"{one['id']}.observed.span.start")

    candidate = deepcopy(issued)
    rows = {row["id"]: row for row in candidate["cases"]}
    orchard = rows["zip229-indexed-orchard-action-1"]
    ironwood = rows["zip229-indexed-ironwood-action-1"]
    ironwood["observed"]["scope"] = orchard["observed"]["scope"]
    refuses("prepared-other-pool-same-ordinal-scope", candidate, f"{ironwood['id']}.observed.scope.request")
    return controls
