"""Exact-block digest cases selected independently of the digest case generator."""
from __future__ import annotations

from typing import Any

from historical_v6_bytes import SYNTHETIC_INPUT_SHA256
from observations import canonical_hash
from qualification import require
import v6_cases
import v6_reference

Json = dict[str, Any]

_DISTINCT = "v6-mixed-all-formats-two-v6"
_EQUAL = "v6-mixed-repeated-identical-v6"
_FORMATS = {
    _DISTINCT: ("v1", "effective-v2", "v3", "v4", "v5", "v6", "v6"),
    _EQUAL: ("v1", "v6", "effective-v2", "v6"),
}
_INDICES = {_DISTINCT: (5, 6), _EQUAL: (1, 3)}
_POSITIVES = {f"zip229-occurrence-{prefix}-{index}-{operation}"
              for prefix, indices in (("different", (5, 6)), ("identical", (1, 3)))
              for index in indices for operation in ("txid", "authorization")}
_REFUSALS = {"zip229-occurrence-wrong-offset": ("occurrence", "source-interval"),
             "zip229-occurrence-not-v6": ("occurrence", "not-v6"),
             "zip229-occurrence-nonselected-equal": ("occurrence", "source-interval")}
REQUIRED_IDS = _POSITIVES | _REFUSALS.keys()


def cases() -> list[Json]:
    original = v6_cases.cases()
    require(canonical_hash({row["id"]: {"family": row["family"], "request": row["request"]}
                            for row in original}) == SYNTHETIC_INPUT_SHA256,
            "ZIP229 original-block fixture matrix differs from the accepted byte qualification")
    locations = {row["id"]: row["request"] for row in original if row["id"] in _FORMATS}
    require(locations.keys() == _FORMATS.keys(), "missing original supported-block selections")
    observations = {name: v6_reference.observe(req) for name, req in locations.items()}
    for name, decoded in observations.items():
        require(decoded["status"] == "ok" and tuple(t["classification"] for t in decoded["view"]["transactions"])
                == _FORMATS[name], f"{name}: exact block format order changed")

    cases = []
    for key, prefix in ((_DISTINCT, "different"), (_EQUAL, "identical")):
        left, right = _INDICES[key]
        locations_for_block = observations[key]["view"]["transactions"]
        first, second = locations_for_block[left], locations_for_block[right]
        require((first["wireHex"] == second["wireHex"]) is (key == _EQUAL)
                and first["location"][1] <= second["location"][0], f"{key}: distinct occurrence obligation lost")
        for occurrence, body in ((left, first), (right, second)):
            start, limit = body["location"]
            for operation in ("txid", "authorization"):
                identifier = f"zip229-occurrence-{prefix}-{occurrence}-{operation}"
                job = 229_000 + len(cases)
                request = {"id": identifier, "job": job, "occurrence": occurrence, "request": None,
                           "sourceHex": locations[key]["bytes"], "start": start, "limit": limit,
                           "operation": operation, "signing": None}
                cases.append({"id": identifier, "request": request, "refusal": None})

    by_id = {row["id"]: row["request"] for row in cases}
    for identifier, original, occurrence in (
        ("zip229-occurrence-wrong-offset", "zip229-occurrence-different-5-txid", 6),
        ("zip229-occurrence-not-v6", "zip229-occurrence-different-5-txid", 4),
        ("zip229-occurrence-nonselected-equal", "zip229-occurrence-identical-1-txid", 3),
    ):
        request = dict(by_id[original], id=identifier, occurrence=occurrence, job=229_000 + len(cases))
        cases.append({"id": identifier, "request": request, "refusal": _REFUSALS[identifier]})
    require({row["id"] for row in cases} == REQUIRED_IDS and len(cases) == len(REQUIRED_IDS),
            "ZIP229 original block occurrence obligations differ")
    return cases


def check_pairs(compared: dict[str, Json]) -> None:
    for operation in ("txid", "authorization"):
        first = compared[f"zip229-occurrence-identical-1-{operation}"]
        second = compared[f"zip229-occurrence-identical-3-{operation}"]
        require(first["source"]["wireHex"] == second["source"]["wireHex"] and
                first["digest"] == second["digest"] and
                first["layers"][0]["requests"][0]["occurrence"] == 1 and
                second["layers"][0]["requests"][0]["occurrence"] == 3,
                "ZIP229 repeated payloads lost their distinct qualified occurrences")
