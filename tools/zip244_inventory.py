"""Independent required inventory for the ZIP 244 qualification gate.

This module deliberately derives frozen literal cells only from the pinned Zebra
corpus.  It does not consume ``qualification_cases`` to decide which frozen slots,
source bindings, or distinguishing relations are required.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
from pathlib import Path
from typing import Any

import zip244_cases as pinned
import zip244_reference as reference

Json = dict[str, Any]


class InventoryError(ValueError):
    """The qualification input no longer satisfies the reviewed inventory."""


_SLOT_TYPES = (
    ("sighash-all", 0x01),
    ("sighash-none", 0x02),
    ("sighash-single", 0x03),
    ("sighash-all-anyonecanpay", 0x81),
    ("sighash-none-anyonecanpay", 0x82),
    ("sighash-single-anyonecanpay", 0x83),
)
_SLOT_TYPE = dict(_SLOT_TYPES)
_INVALID_SINGLE = ((0, "single", 0x03), (0, "single-anyonecanpay", 0x83),
                   (7, "single", 0x03), (7, "single-anyonecanpay", 0x83),
                   (8, "single", 0x03), (8, "single-anyonecanpay", 0x83))

_NONCANONICAL_COMPACT = (
    ("transparent-input-count", "txid"),
    ("transparent-output-count", "authorization"),
    ("transparent-input-script-length", "signature"),
    ("transparent-output-script-length", "txid"),
    ("sapling-spend-count", "authorization"),
    ("sapling-output-count", "signature"),
    ("orchard-action-count", "txid"),
    ("orchard-proof-length", "authorization"),
)

# These are deliberate semantic fixtures, not family-membership surrogates.  The
# selected source extents are frozen so equal V5 bytes at occurrences 3 and 6
# cannot be collapsed into one row.
_MIXED_SOURCE_SHA256 = "92d6e5ca28fabca47d6c037cc5eecdb449afec032eaf53c273432513b58e01ca"
_MIXED_SPANS = {
    3: (1528, 13726, "988f5c522bf2a0fb62af867cc222f41ab4bf3c35abe348d7dab836f2c2442c9f"),
    5: (13755, 25953, "f7a800c0b1cfa22d5631258d4505f7f3311a55af7f158e975722aeee83c19909"),
    6: (25953, 38151, "988f5c522bf2a0fb62af867cc222f41ab4bf3c35abe348d7dab836f2c2442c9f"),
    7: (38151, 47316, "8622cb3294a3da1fd0c8fba3368ade5cc0b9d399a4d40a0ef3c14b9a90aa5857"),
}

_AUTH_ONLY = (
    "zip244-script-sig-auth-only",
    "zip244-sapling-proof-auth-only",
    "zip244-sapling-spend-authsig-auth-only",
    "zip244-sapling-output-proof-auth-only",
    "zip244-sapling-binding-auth-only",
    "zip244-orchard-action-authsig-auth-only",
    "zip244-orchard-binding-auth-only",
    "zip244-orchard-proof-auth-only",
)

# The ordering and orientation are part of the reviewed inventory: equality is
# symmetric, but a relation must still name its baseline, mutation and mode.
_AUTH_RELATIONS = tuple(
    pair
    for identifier in _AUTH_ONLY
    for pair in (("asymmetric-base-txid", identifier, True),
                 ("asymmetric-base-authorization", f"{identifier}-authorization", False),
                 ("asymmetric-base-signature", f"{identifier}-signature", True))
)


REQUIRED_DISTINGUISHING_PAIRS = (
    ("outputs-only-id", "outputs-only-shielded", True),
    ("nu5-empty-id", "nu62-empty-id", False),
    ("mixed-3-txid", "mixed-5-txid", False),
    ("mixed-3-txid", "mixed-6-txid", True),
    ("mixed-3-txid", "mixed-7-txid", False),
    ("mixed-3-authorization", "mixed-5-authorization", True),
    ("mixed-3-authorization", "mixed-6-authorization", True),
    ("mixed-3-authorization", "mixed-7-authorization", False),
    ("mixed-3-signature", "mixed-5-signature", False),
    ("mixed-3-signature", "mixed-6-signature", True),
    ("mixed-3-signature", "mixed-7-signature", False),
    *_AUTH_RELATIONS,
    ("asymmetric-base-txid", "zip244-transparent-output-effect", False),
    ("asymmetric-base-authorization", "zip244-transparent-output-effect-authorization", True),
    ("asymmetric-base-signature", "shielded-context-reordered", False),
    ("asymmetric-base-signature", "shielded-context-duplicated", False),
    ("asymmetric-base-signature", "shielded-context-unselected-amount", False),
    ("asymmetric-base-signature", "shielded-context-unselected-script", False),
    ("asymmetric-base-signature", "shielded-context-other-transaction", False),
    ("context-base-1", "zip244-unselected-context-nonacp", False),
    ("context-base-129", "zip244-unselected-context-acp", True),
    ("context-base-1", "zip244-unselected-script-nonacp", False),
    ("context-base-129", "zip244-selected-context-acp", False),
)



def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise InventoryError(detail)



def _equal(actual: object, expected: object, label: str) -> None:
    if type(actual) is not type(expected):
        raise InventoryError(f"{label}: type differs")
    if isinstance(expected, dict):
        _require(set(actual) == set(expected), f"{label}: key set differs")
        for key in expected:
            _equal(actual[key], expected[key], f"{label}.{key}")
    elif isinstance(expected, list):
        _require(len(actual) == len(expected), f"{label}: length differs")
        for index, (actual_item, expected_item) in enumerate(zip(actual, expected, strict=True)):
            _equal(actual_item, expected_item, f"{label}[{index}]")
    elif actual != expected:
        raise InventoryError(f"{label}: value differs")



def _request(case: Json, label: str) -> Json:
    request = case.get("request")
    _require(isinstance(request, dict), f"{label}: request is absent")
    _require(set(request) == {"id", "job", "occurrence", "request", "sourceHex", "start", "limit", "operation", "signing"},
             f"{label}: request key set differs")
    _require(request["id"] == case.get("id"), f"{label}: request ID differs")
    _require(type(request["job"]) is int and request["job"] >= 0, f"{label}: invalid job")
    _require(type(request["occurrence"]) is int and request["occurrence"] >= 0, f"{label}: invalid occurrence")
    _require(type(request["sourceHex"]) is str, f"{label}: source is not hexadecimal text")
    try:
        bytes.fromhex(request["sourceHex"])
    except ValueError as error:
        raise InventoryError(f"{label}: source is not hexadecimal text") from error
    _require(type(request["start"]) is int and type(request["limit"]) is int,
             f"{label}: interval is not integral")
    return request



def _standard_native(case: Json, label: str) -> None:
    _equal(case.get("native"), {"expectation": "success", "kind": "zebra-production"}, f"{label}.native")



def _pinned_cell_inventory(root: Path) -> tuple[dict[tuple[int, str], Json], set[tuple[int, str]]]:
    applicable: dict[tuple[int, str], Json] = {}
    inapplicable: set[tuple[int, str]] = set()
    for vector in pinned.zebra_vectors(root):
        number = vector["number"]
        for slot, operation, digest in (("txid", "txid", vector["txid"].hex()),
                                        ("authorization", "authorization", vector["auth"].hex()),
                                        ("sighash-shielded", "signature", vector["shielded"].hex())):
            applicable[number, slot] = {"operation": operation, "digest": digest, "hashType": None}
        for slot, hash_type in _SLOT_TYPES:
            digest = vector["slots"][slot]
            if digest is None:
                inapplicable.add((number, slot))
            else:
                applicable[number, slot] = {"operation": "signature", "digest": digest, "hashType": hash_type}
    return applicable, inapplicable



def _validate_literal(case: Json, vector: Json, slot: str, expected: Json) -> None:
    label = case["id"]
    request = _request(case, label)
    tx = vector["tx"]
    suffix = "shielded" if slot == "sighash-shielded" else slot
    _require(case["id"] == f"zip244-literal-{vector['number']:02d}-{suffix}", f"{label}: literal ID differs")
    _equal(case.get("literal"), {"slot": slot, "digest": expected["digest"], "vector": vector["number"]},
           f"{label}.literal")
    _equal(case.get("pin"), {"repository": "zebra", "revision": pinned.ZEBRA_PIN,
                               "path": pinned.ZEBRA_VECTOR.as_posix(), "sha256": pinned.ZEBRA_VECTOR_SHA256},
           f"{label}.pin")
    _require(request["operation"] == expected["operation"], f"{label}: literal operation differs")
    _require(request["sourceHex"] == tx.hex() and request["start"] == 0 and request["limit"] == len(tx)
             and request["occurrence"] == 0, f"{label}: original transaction interval differs")
    if expected["operation"] == "signature":
        signing = {"target": "shielded", "inputIndex": None, "hashType": None,
                   "previousOutputs": vector["previousOutputs"]}
        if expected["hashType"] is not None:
            signing = {"target": "transparent", "inputIndex": vector["transparentInput"],
                       "hashType": expected["hashType"], "previousOutputs": vector["previousOutputs"]}
        _equal(request["signing"], signing, f"{label}.signing")
        _require(request["request"] == vector["number"], f"{label}: signing request binding differs")
    else:
        _require(request["signing"] is None and request["request"] is None, f"{label}: nonsigning binding differs")
    prefix, stage = ((reference.TXID_PREFIX, "v5TxId") if expected["operation"] == "txid"
                     else (reference.AUTH_PREFIX, "v5Auth") if expected["operation"] == "authorization"
                     else (reference.TXID_PREFIX, "v5Signature"))
    fixture_expected = case.get("expected")
    _require(isinstance(fixture_expected, dict) and set(fixture_expected) == {"classification", "domain", "digest"}
             and type(fixture_expected["classification"]) is str, f"{label}: frozen expectation differs")
    _equal(fixture_expected["digest"], expected["digest"], f"{label}.expected.digest")
    _equal(fixture_expected["domain"], {"rootStage": stage, "personalization": (prefix + tx[8:12]).hex()},
           f"{label}.expected.domain")
    _standard_native(case, label)



def _validate_frozen_cells(root: Path, cases: list[Json], by_id: dict[str, Json]) -> dict[str, int]:
    vectors = {vector["number"]: vector for vector in pinned.zebra_vectors(root)}
    applicable, inapplicable = _pinned_cell_inventory(root)
    literals = [case for case in cases if "literal" in case]
    actual: dict[tuple[int, str], Json] = {}
    for case in literals:
        literal = case.get("literal")
        _require(isinstance(literal, dict) and set(literal) == {"slot", "digest", "vector"},
                 f"{case.get('id')}: malformed frozen-cell metadata")
        key = (literal["vector"], literal["slot"])
        _require(key not in actual, f"duplicate frozen ZIP244 cell {key}")
        _require(key in applicable, f"inapplicable or unknown frozen ZIP244 cell {key}")
        actual[key] = case
    _require(set(actual) == set(applicable),
             f"frozen ZIP244 cell inventory differs: missing={sorted(set(applicable) - set(actual))}, "
             f"unexpected={sorted(set(actual) - set(applicable))}")
    _require(len(literals) == 60, "frozen ZIP244 positive count differs")
    for key, expected in applicable.items():
        _validate_literal(actual[key], vectors[key[0]], key[1], expected)
    for number, slot in inapplicable:
        forbidden = f"zip244-literal-{number:02d}-{slot}"
        _require(forbidden not in by_id, f"inapplicable frozen ZIP244 cell was promoted: {(number, slot)}")
    return {"applicableFrozenCells": len(applicable), "inapplicableFrozenCells": len(inapplicable)}



def _validate_invalid_single(root: Path, cases: list[Json]) -> None:
    vectors = {vector["number"]: vector for vector in pinned.zebra_vectors(root)}
    rows = [case for case in cases if case.get("family") == "zip244-invalid-single"]
    actual = {(case.get("metadata", {}).get("vector"), case.get("metadata", {}).get("literalSlot")): case for case in rows}
    required = {(number, f"sighash-{label}"): (number, label, hash_type)
                for number, label, hash_type in _INVALID_SINGLE}
    _require(set(actual) == set(required) and len(rows) == len(required), "six invalid SINGLE cells differ")
    for key, (number, label, hash_type) in required.items():
        case, vector = actual[key], vectors[number]
        request = _request(case, case["id"])
        _require(case["id"] == f"zip244-literal-{number:02d}-invalid-{label}", f"{case['id']}: invalid SINGLE ID differs")
        _equal(request["signing"], {"target": "transparent", "inputIndex": vector["transparentInput"],
                                     "hashType": hash_type, "previousOutputs": vector["previousOutputs"]},
               f"{case['id']}.signing")
        _require(request["operation"] == "signature" and request["request"] == number and request["occurrence"] == 0
                 and request["sourceHex"] == vector["tx"].hex() and request["start"] == 0
                 and request["limit"] == len(vector["tx"]), f"{case['id']}: invalid SINGLE source binding differs")
        _equal(case.get("expectedRefusal"), {"kind": "context", "code": "single-missing-output"},
               f"{case['id']}.expectedRefusal")
        _equal(case.get("native"), {"expectation": "refused", "kind": "observer-precondition",
                                     "code": "single-missing-output"}, f"{case['id']}.native")



def _noncanonical_compact_source(field: str) -> bytes:
    header = (reference.V5_VERSION_WORD.to_bytes(4, "little")
              + reference.V5_GROUP_ID.to_bytes(4, "little") + bytes(12))
    overlong_zero = b"\xfd\x00\x00"
    fields = {
        "transparent-input-count": header + overlong_zero + bytes(4),
        "transparent-output-count": header + b"\x00" + overlong_zero + bytes(3),
        "transparent-input-script-length": header + b"\x01" + bytes(36) + overlong_zero + bytes(8),
        "transparent-output-script-length": header + b"\x00\x01" + bytes(8) + overlong_zero + bytes(3),
        "sapling-spend-count": header + bytes(2) + overlong_zero + bytes(2),
        "sapling-output-count": header + bytes(3) + overlong_zero + b"\x00",
        "orchard-action-count": header + bytes(4) + overlong_zero,
        "orchard-proof-length": header + bytes(4) + b"\x01" + bytes(820) + bytes(41) + overlong_zero + bytes(128),
    }
    return fields[field]


def _validate_noncanonical_compact(by_id: dict[str, Json]) -> None:
    identifiers = {f"zip244-noncanonical-compact-{field}" for field, _ in _NONCANONICAL_COMPACT}
    rows = [case for case in by_id.values() if case.get("family") == "zip244-noncanonical-compact"]
    _require({case["id"] for case in rows} == identifiers and len(rows) == len(_NONCANONICAL_COMPACT),
             "noncanonical CompactSize fixture inventory differs")
    for index, (field, operation) in enumerate(_NONCANONICAL_COMPACT):
        identifier = f"zip244-noncanonical-compact-{field}"
        case = by_id[identifier]
        request = _request(case, identifier)
        source = _noncanonical_compact_source(field)
        signing = ({"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": []}
                   if operation == "signature" else None)
        _require(request["operation"] == operation and request["job"] == 60_000 + index
                 and request["request"] == (60_000 + index if signing is not None else None)
                 and request["occurrence"] == 0 and request["sourceHex"] == source.hex()
                 and request["start"] == 0 and request["limit"] == len(source),
                 f"{identifier}: fixed operation or source binding differs")
        _equal(request["signing"], signing, f"{identifier}.signing")
        _equal(case.get("expectedRefusal"), {"kind": "source", "code": "noncanonical-compact"},
               f"{identifier}.expectedRefusal")
        _equal(case.get("leanRefusal"), ("wire", "malformed"), f"{identifier}.leanRefusal")
        _equal(case.get("metadata"), {"compactField": field, "canonicalEncoding": "00",
                                      "noncanonicalEncoding": "fd0000", "leanReaderError": "nonCanonical",
                                      "leanProbeRefusal": {"kind": "wire", "code": "malformed"}},
               f"{identifier}.metadata")
        _equal(case.get("native"), {"expectation": "inapplicable"}, f"{identifier}.native")
        _require("expected" not in case and "literal" not in case,
                 f"{identifier}: source refusal was treated as a digest expectation")


def _signature(case: Json, label: str) -> Json:
    request = _request(case, label)
    _require(request["operation"] == "signature" and isinstance(request["signing"], dict),
             f"{label}: signature request is absent")
    _require(set(request["signing"]) == {"target", "inputIndex", "hashType", "previousOutputs"},
             f"{label}: signing key set differs")
    return request



def _validate_nonzero_modes(root: Path, by_id: dict[str, Json]) -> None:
    vector = pinned.zebra_vectors(root)[5]
    for slot, hash_type in _SLOT_TYPES:
        identifier = f"zip244-mode-nonzero-{slot}"
        _require(identifier in by_id, f"missing legal nonzero signing mode {identifier}")
        case = by_id[identifier]
        request = _signature(case, identifier)
        _require(case.get("family") == "zip244-signing-modes", f"{identifier}: mode family differs")
        _equal(request["signing"], {"target": "transparent", "inputIndex": 1, "hashType": hash_type,
                                     "previousOutputs": vector["previousOutputs"]}, f"{identifier}.signing")
        _require(request["sourceHex"] == vector["tx"].hex() and request["start"] == 0 and request["limit"] == len(vector["tx"])
                 and request["occurrence"] == 0 and request["request"] == 5, f"{identifier}: source binding differs")
        _equal(case.get("metadata"), {"mode": slot, "inputIndex": 1, "correspondingOutput": 1,
                                       "sequenceCommitted": not bool(hash_type & 0x80)}, f"{identifier}.metadata")
        _standard_native(case, identifier)



def _same_source(left: Json, right: Json, label: str) -> None:
    for field in ("sourceHex", "start", "limit"):
        _require(left[field] == right[field], f"{label}: source binding differs at {field}")



def _validate_context_substitutions(root: Path, by_id: dict[str, Json]) -> None:
    base = _signature(by_id["asymmetric-base-signature"], "asymmetric-base-signature")
    previous = base["signing"]["previousOutputs"]
    _require(base["signing"]["target"] == "shielded" and previous, "asymmetric base has no real previous-output vector")
    shielded = {
        "reordered": list(reversed(previous)),
        "duplicated": [previous[0]] * len(previous),
        "unselected-amount": [{**previous[0], "value": previous[0]["value"] + 1}, *previous[1:]],
        "unselected-script": [{**previous[0], "scriptPubKey": "51"}, *previous[1:]],
    }
    foreign = {tuple((coin["value"], coin["scriptPubKey"]) for coin in vector["previousOutputs"])
               for vector in pinned.zebra_vectors(root)}
    for name in ("reordered", "duplicated", "unselected-amount", "unselected-script", "other-transaction"):
        identifier = f"shielded-context-{name}"
        _require(identifier in by_id, f"missing shielded context binding {identifier}")
        case = by_id[identifier]
        request = _signature(case, identifier)
        _require(case.get("family") == "zip244-previous-outputs", f"{identifier}: context family differs")
        _same_source(request, base, identifier)
        signing = request["signing"]
        _require(signing["target"] == "shielded" and signing["inputIndex"] is None and signing["hashType"] is None,
                 f"{identifier}: shielded target binding differs")
        if name == "other-transaction":
            observed = tuple((coin["value"], coin["scriptPubKey"]) for coin in signing["previousOutputs"])
            _require(observed in foreign and signing["previousOutputs"] != previous,
                     f"{identifier}: foreign canonical context differs")
        else:
            _equal(signing["previousOutputs"], shielded[name], f"{identifier}.previousOutputs")
    for tag in (1, 0x81):
        identifier = f"context-base-{tag}"
        _require(identifier in by_id, f"missing context baseline {identifier}")
        request = _signature(by_id[identifier], identifier)
        _same_source(request, base, identifier)
        _equal(request["signing"], {"target": "transparent", "inputIndex": 1, "hashType": tag,
                                     "previousOutputs": previous}, f"{identifier}.signing")
    substitutions = {
        "zip244-unselected-context-nonacp": (1, [{**previous[0], "value": previous[0]["value"] + 1}, *previous[1:]],
                                               {"expectedRelation": "signature-changes-non-ACP", "changedPreviousIndex": 0}),
        "zip244-unselected-context-acp": (0x81, [{**previous[0], "value": previous[0]["value"] + 1}, *previous[1:]],
                                            {"expectedRelation": "signature-preserves-unselected-ACP", "changedPreviousIndex": 0}),
        "zip244-unselected-script-nonacp": (1, [{**previous[0], "scriptPubKey": "51"}, *previous[1:]],
                                              {"expectedRelation": "signature-changes-non-ACP", "changedPreviousIndex": 0,
                                               "changedField": "scriptPubKey"}),
        "zip244-selected-context-acp": (0x81, [*previous[:1], {**previous[1], "value": previous[1]["value"] + 1}, *previous[2:]],
                                         {"expectedRelation": "signature-changes-selected-ACP", "changedPreviousIndex": 1}),
    }
    for identifier, (tag, changed, metadata) in substitutions.items():
        _require(identifier in by_id, f"missing transparent context substitution {identifier}")
        case = by_id[identifier]
        request = _signature(case, identifier)
        _same_source(request, base, identifier)
        _equal(request["signing"], {"target": "transparent", "inputIndex": 1, "hashType": tag,
                                     "previousOutputs": changed}, f"{identifier}.signing")
        _equal(case.get("metadata"), metadata, f"{identifier}.metadata")



def _validate_shielded_use(by_id: dict[str, Json]) -> None:
    expected = {
        "zip244-shielded-ordinary-with-transparent-inputs": ("ordinary-with-transparent-inputs", True),
        "zip244-shielded-no-inputs": ("no-inputs", False),
        "zip244-shielded-sapling-output-only": ("sapling-output-only", False),
        "zip244-shielded-orchard-action-binding": ("orchard-action-binding", False),
        "zip244-shielded-coinbase-1": ("coinbase", False),
        "zip244-shielded-coinbase-2": ("coinbase", False),
        "zip244-shielded-coinbase-3": ("coinbase", False),
        "outputs-only-shielded": (None, False),
    }
    for identifier, (use_site, needs_previous) in expected.items():
        _require(identifier in by_id, f"missing real shielded-use row {identifier}")
        case = by_id[identifier]
        request = _signature(case, identifier)
        _require(case.get("family") == "zip244-shielded-use-sites", f"{identifier}: shielded-use family differs")
        signing = request["signing"]
        _require(signing["target"] == "shielded" and signing["inputIndex"] is None and signing["hashType"] is None,
                 f"{identifier}: shielded-use target differs")
        _require(bool(signing["previousOutputs"]) is needs_previous, f"{identifier}: shielded-use context differs")
        if use_site is not None:
            metadata = case.get("metadata")
            _require(isinstance(metadata, dict) and metadata.get("useSite") == use_site
                     and metadata.get("previousOutputCount") == len(signing["previousOutputs"]),
                     f"{identifier}: shielded-use metadata differs")



def _validate_mixed_source(by_id: dict[str, Json], wrong_blocks: list[tuple[Json, tuple[str, str]]]) -> None:
    source: bytes | None = None
    for ordinal, (start, limit, selected_sha256) in _MIXED_SPANS.items():
        for operation in ("txid", "authorization", "signature"):
            identifier = f"mixed-{ordinal}-{operation}"
            _require(identifier in by_id, f"missing source occurrence {identifier}")
            request = _request(by_id[identifier], identifier)
            _require(by_id[identifier].get("family") == "zip244-source-occurrence", f"{identifier}: source family differs")
            _require(request["operation"] == operation and request["occurrence"] == ordinal and request["job"] == 100_000,
                     f"{identifier}: source ordinal binding differs")
            _require(request["start"] == start and request["limit"] == limit, f"{identifier}: source span differs")
            _require((request["signing"] is None) == (operation != "signature")
                     and (request["request"] is None) == (operation != "signature"),
                     f"{identifier}: source operation binding differs")
            raw = bytes.fromhex(request["sourceHex"])
            if source is None:
                source = raw
            _require(raw == source and hashlib.sha256(raw).hexdigest() == _MIXED_SOURCE_SHA256,
                     f"{identifier}: source block bytes differ")
            _require(hashlib.sha256(raw[start:limit]).hexdigest() == selected_sha256,
                     f"{identifier}: selected source bytes differ")
            if operation == "signature":
                signing = request["signing"]
                _require(signing["target"] == "shielded" and signing["inputIndex"] is None and signing["hashType"] is None,
                         f"{identifier}: shielded source signing differs")
                _require(bool(signing["previousOutputs"]) is (ordinal != 7),
                         f"{identifier}: source signing context differs")
    _require(source is not None and source[1528:13726] == source[25953:38151]
             and source[13755:25953] != source[1528:13726], "equal selected bytes lost distinct source ordinals")
    expected_wrong = {
        "mixed-wrong-v5-range": (5, ("occurrence", "source-interval")),
        "mixed-right-range-v3-index": (2, ("occurrence", "not-v5")),
        "mixed-right-range-no-occurrence": (99, ("occurrence", "not-v5")),
    }
    _require(len(wrong_blocks) == len(expected_wrong), "source occurrence refusal inventory differs")
    for request, refusal in wrong_blocks:
        identifier = request.get("id")
        _require(identifier in expected_wrong, f"unknown source occurrence refusal {identifier}")
        occurrence, expected_refusal = expected_wrong.pop(identifier)
        _require(refusal == expected_refusal and request["occurrence"] == occurrence and request["operation"] == "txid"
                 and request["signing"] is None and request["request"] is None and request["job"] == 100_000,
                 f"{identifier}: source occurrence refusal differs")
        _require(bytes.fromhex(request["sourceHex"]) == source and request["start"] == 1528 and request["limit"] == 13726,
                 f"{identifier}: source occurrence refusal span differs")
    _require(not expected_wrong, f"missing source occurrence refusals {sorted(expected_wrong)}")



def validate(root: Path, cases: list[Json], pairs: list[tuple[str, str, bool]],
             wrong_blocks: list[tuple[Json, tuple[str, str]]]) -> Json:
    """Fail closed unless the complete independently specified inventory is present."""
    ids = [case.get("id") for case in cases]
    _require(all(type(identifier) is str and identifier for identifier in ids), "ZIP244 fixture lacks a stable ID")
    _require(len(ids) == len(set(ids)), "ZIP244 fixture IDs are not unique")
    by_id = {case["id"]: case for case in cases}
    frozen_counts = _validate_frozen_cells(root, cases, by_id)
    _validate_invalid_single(root, cases)
    _validate_noncanonical_compact(by_id)
    _validate_nonzero_modes(root, by_id)
    _validate_context_substitutions(root, by_id)
    _validate_shielded_use(by_id)
    _validate_mixed_source(by_id, wrong_blocks)
    _require(tuple(pairs) == REQUIRED_DISTINGUISHING_PAIRS,
             "ZIP244 distinguishing pairs differ from the independently required ordered inventory")
    return {"schemaVersion": 1, "inventory": "zip244-independent-source-bound-v1", **frozen_counts,
            "invalidSingleCells": len(_INVALID_SINGLE), "noncanonicalCompactCells": len(_NONCANONICAL_COMPACT),
            "sourceBindings": len(_MIXED_SPANS), "distinguishingPairs": len(REQUIRED_DISTINGUISHING_PAIRS)}



def _must_reject(label: str, action) -> Json:
    try:
        action()
    except InventoryError as error:
        return {"id": label, "outcome": "rejected", "diagnostic": str(error)}
    raise InventoryError(f"{label}: mandatory inventory control was accepted")



def exercise_controls(root: Path, cases: list[Json], pairs: list[tuple[str, str, bool]],
                      wrong_blocks: list[tuple[Json, tuple[str, str]]]) -> list[Json]:
    """Execute local anti-false-pass poisons before worker processes are started."""
    validate(root, cases, pairs, wrong_blocks)
    controls = []
    controls.append(_must_reject("frozen-slot-omission", lambda: validate(
        root, [case for case in cases if case["id"] != "zip244-literal-00-txid"], pairs, wrong_blocks)))

    duplicate = deepcopy(cases)
    recipient = next(case for case in duplicate if case["id"] == "zip244-literal-00-txid")
    donor = next(case for case in duplicate if case["id"] == "zip244-literal-01-txid")
    recipient["literal"] = deepcopy(donor["literal"])
    recipient["expected"] = deepcopy(donor["expected"])
    recipient["request"].update({key: deepcopy(value) for key, value in donor["request"].items()
                                  if key not in {"id", "job"}})
    controls.append(_must_reject("preserved-id-duplicate-literal", lambda: validate(root, duplicate, pairs, wrong_blocks)))

    swapped = deepcopy(cases)
    recipient = next(case for case in swapped if case["id"] == "shielded-context-reordered")
    donor = next(case for case in swapped if case["id"] == "shielded-context-duplicated")
    recipient["request"]["signing"] = deepcopy(donor["request"]["signing"])
    controls.append(_must_reject("label-preserved-context-substitution", lambda: validate(root, swapped, pairs, wrong_blocks)))

    shielded_removed = {"shielded-context-reordered", "shielded-context-duplicated", "shielded-context-unselected-amount",
                        "shielded-context-unselected-script", "shielded-context-other-transaction"}
    controls.append(_must_reject("shielded-context-subfamily-omission", lambda: validate(
        root, [case for case in cases if case["id"] not in shielded_removed], pairs, wrong_blocks)))

    omitted_pairs = [pair for pair in pairs if pair != ("context-base-129", "zip244-unselected-context-acp", True)]
    controls.append(_must_reject("distinguishing-pair-omission", lambda: validate(root, cases, omitted_pairs, wrong_blocks)))

    reversed_pairs = list(pairs)
    index = reversed_pairs.index(("context-base-129", "zip244-unselected-context-acp", True))
    reversed_pairs[index] = ("zip244-unselected-context-acp", "context-base-129", True)
    controls.append(_must_reject("distinguishing-pair-reversal", lambda: validate(root, cases, reversed_pairs, wrong_blocks)))
    controls.append(_must_reject("noncanonical-compact-omission", lambda: validate(
        root, [case for case in cases if case["id"] != "zip244-noncanonical-compact-orchard-proof-length"],
        pairs, wrong_blocks)))
    return controls
