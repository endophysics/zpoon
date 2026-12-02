"""Independent required inventory for the ZIP 244 qualification gate.

This module deliberately derives frozen literal cells only from the pinned Zebra
corpus.  It does not consume ``qualification_cases`` to decide which frozen slots,
source bindings, or distinguishing relations are required.
"""
from __future__ import annotations

from copy import deepcopy
from functools import lru_cache
import hashlib
from pathlib import Path
from typing import Any

import v5_cases as authored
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

SHIELDED_USE_IDS = (
    "zip244-shielded-ordinary-with-transparent-inputs",
    "zip244-shielded-no-inputs",
    "zip244-shielded-sapling-output-only",
    "zip244-shielded-orchard-action-binding",
    "zip244-shielded-coinbase-1",
    "zip244-shielded-coinbase-2",
    "zip244-shielded-coinbase-3",
)
SHIELDED_SHAPE_EVIDENCE_IDS = SHIELDED_USE_IDS + ("outputs-only-shielded",)
_INVALID_HASH_TAGS = tuple(tag for tag in range(256) if tag not in {1, 2, 3, 0x81, 0x82, 0x83})
_INVALID_HASH_IDS = tuple(f"zip244-invalid-hash-tag-{tag:03d}" for tag in _INVALID_HASH_TAGS)
_INVALID_SINGLE_IDS = tuple(
    f"zip244-literal-{number:02d}-invalid-{label}" for number, label, _ in _INVALID_SINGLE
)
_UNUSUAL_HASH_TYPES = (
    ("negative", -1), ("byte-overflow", 256), ("u32-overflow", 1 << 32),
    ("json-boolean", True), ("json-float", 1.5),
)
_CONTEXT_CASE_IDS = (
    "zip244-invalid-input-index-negative", "zip244-invalid-input-index-past-last",
    "zip244-invalid-input-index-json-boolean", "zip244-invalid-previous-output-count",
)
_MODE_IDS = tuple(f"zip244-mode-nonzero-{slot}" for slot, _ in _SLOT_TYPES)
_PREVIOUS_OUTPUT_IDS = ("zip244-previous-script-compact-252", "zip244-previous-script-compact-253")
_CIPHERTEXT_CELLS = tuple(
    (pool, offset) for pool in ("sapling", "orchard") for offset in (51, 52, 563, 564, 579)
)
_CIPHERTEXT_IDS = tuple(f"zip244-{pool}-ciphertext-{offset:03d}" for pool, offset in _CIPHERTEXT_CELLS)
_RAW_V5_KEYS = (
    "v5-presence-all-absent", "v5-presence-transparent-only", "v5-presence-sapling-spend-only",
    "v5-presence-sapling-output-only-zero-balance", "v5-presence-sapling-both",
    "v5-presence-orchard-only", "v5-presence-all-pools", "v5-asymmetric-multi",
    "v5-sapling-proof-order-swap", "v5-orchard-signature-order-swap",
    "v5-orchard-proof-below-zero", "v5-orchard-proof-nu62-zero",
    "v5-orchard-proof-at-canonical", "v5-orchard-proof-above", "v5-scalars-unknown-branch",
    "v5-scalars-reserved-orchard-flags", "v5-scalars-sapling-int64-min",
    "v5-scalars-orchard-int64-max", "v5-orchard-reserved-bit2-nu63",
    "v5-orchard-disabled-spends-retain-actions", "v5-nonzero-start-bounded-prefix",
    "v5-same-source-replaced-surroundings", "v5-prefix-preserves-selected-trailing",
)
_TYPED_NATIVE_V5_KEYS = (
    "v5-original-mainnet-sapling", "v5-original-testnet-spend-orchard",
    "v5-original-testnet-all-bundles", "v5-presence-all-absent",
    "v5-presence-transparent-only", "v5-presence-sapling-spend-only",
    "v5-presence-sapling-output-only-zero-balance", "v5-presence-sapling-both",
    "v5-presence-orchard-only", "v5-presence-all-pools", "v5-asymmetric-multi",
    "v5-orchard-proof-below-zero", "v5-orchard-proof-nu62-zero",
    "v5-orchard-proof-at-canonical", "v5-orchard-proof-above", "v5-scalars-unknown-branch",
    "v5-scalars-reserved-orchard-flags", "v5-scalars-sapling-int64-min",
    "v5-scalars-orchard-int64-max", "v5-orchard-reserved-bit2-nu63",
    "v5-nonzero-start-bounded-prefix",
)
TYPED_NATIVE_CASE_IDS = tuple(f"zip244-native-domain-{key}" for key in _TYPED_NATIVE_V5_KEYS)
_TYPED_REFUSAL_V5_KEYS = {
    "v5-orchard-proof-nu62-zero", "v5-scalars-unknown-branch",
    "v5-scalars-reserved-orchard-flags", "v5-scalars-sapling-int64-min",
    "v5-scalars-orchard-int64-max", "v5-orchard-reserved-bit2-nu63",
}
_SOURCE_BLOCK_IDS = tuple(
    f"mixed-{ordinal}-{operation}" for ordinal in _MIXED_SPANS for operation in ("txid", "authorization", "signature")
)
_PAIR_AUX_IDS = (
    "outputs-only-id", "outputs-only-shielded", "nu5-empty-id", "nu62-empty-id",
    "no-v5-digest-for-v4", "no-v5-digest-for-v6",
    "asymmetric-base-txid", "asymmetric-base-authorization", "asymmetric-base-signature",
    *(f"{identifier}-{operation}" for identifier in _AUTH_ONLY for operation in ("authorization", "signature")),
    "zip244-transparent-output-effect-authorization",
    "shielded-context-reordered", "shielded-context-duplicated",
    "shielded-context-unselected-amount", "shielded-context-unselected-script",
    "shielded-context-other-transaction", "context-base-1", "context-base-129",
    "transparent-refused-no-inputs", "transparent-refused-coinbase",
)
_STATIC_REQUIRED_CASE_IDS = frozenset(
    _INVALID_SINGLE_IDS + _INVALID_HASH_IDS
    + tuple(f"zip244-hash-type-{label}" for label, _ in _UNUSUAL_HASH_TYPES)
    + _CONTEXT_CASE_IDS + _MODE_IDS + _PREVIOUS_OUTPUT_IDS + ("zip244-p2sh-outer-scriptpubkey",)
    + SHIELDED_USE_IDS + tuple(f"zip244-raw-{key}" for key in _RAW_V5_KEYS)
    + ("zip244-trailing-v5-prefix-preserves-selected-trailing",)
    + tuple(f"zip244-noncanonical-compact-{field}" for field, _ in _NONCANONICAL_COMPACT)
    + _CIPHERTEXT_IDS + _AUTH_ONLY
    + ("zip244-orchard-proof-length-excluded", "zip244-transparent-output-effect",
       "zip244-unselected-context-nonacp", "zip244-unselected-context-acp",
       "zip244-unselected-script-nonacp", "zip244-selected-context-acp",
       "zip244-nonzero-source-occurrence")
    + TYPED_NATIVE_CASE_IDS + _PAIR_AUX_IDS + _SOURCE_BLOCK_IDS
)
_REQUIRED_WRONG_BLOCK_IDS = frozenset((
    "mixed-wrong-v5-range", "mixed-right-range-v3-index", "mixed-right-range-no-occurrence",
))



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
    for field, operation in _NONCANONICAL_COMPACT:
        identifier = f"zip244-noncanonical-compact-{field}"
        case = by_id[identifier]
        request = _request(case, identifier)
        source = _noncanonical_compact_source(field)
        signing = ({"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": []}
                   if operation == "signature" else None)
        _require(request["operation"] == operation
                 and ((request["request"] is not None) if signing is not None else request["request"] is None),
                 f"{identifier}: fixed operation binding differs")
        _require(request["occurrence"] == 0 and request["sourceHex"] == source.hex()
                 and request["start"] == 0 and request["limit"] == len(source),
                 f"{identifier}: fixed source binding differs")
        _equal(request["signing"], signing, f"{identifier}.signing")
        _equal(case.get("expectedRefusal"), {"kind": "source", "code": "noncanonical-compact"},
               f"{identifier}.expectedRefusal")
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



def _validate_shielded_use(root: Path, by_id: dict[str, Json]) -> dict[str, Json]:
    sources = _authored_v5_cases(root)
    ordinary = sources["v5-asymmetric-multi"]
    empty = sources["v5-presence-all-absent"]
    output = sources["v5-presence-sapling-output-only-zero-balance"]
    orchard = sources["v5-presence-orchard-only"]
    expected = {
        "zip244-shielded-ordinary-with-transparent-inputs": (
            ordinary["raw"], ordinary["input"]["start"], ordinary["input"]["limit"],
            "ordinary-with-transparent-inputs", "ordinary", 2, 1, 2, 2, 2, True, True,
            _previous_context(2, long_script=True), None,
        ),
        "zip244-shielded-no-inputs": (
            empty["raw"], empty["input"]["start"], empty["input"]["limit"],
            "no-inputs", "no-inputs", 0, 0, 0, 0, 0, False, False, [], None,
        ),
        "zip244-shielded-sapling-output-only": (
            output["raw"], output["input"]["start"], output["input"]["limit"],
            "sapling-output-only", "no-inputs", 0, 0, 0, 1, 0, True, False, [], None,
        ),
        "zip244-shielded-orchard-action-binding": (
            orchard["raw"], orchard["input"]["start"], orchard["input"]["limit"],
            "orchard-action-binding", "no-inputs", 0, 0, 0, 0, 2, False, True, [], None,
        ),
    }
    for number in (1, 2, 3):
        vector = pinned.zebra_vectors(root)[number]
        expected[f"zip244-shielded-coinbase-{number}"] = (
            vector["tx"], 0, len(vector["tx"]), "coinbase", "coinbase",
            1, 1 if number != 2 else 0, 0, 1 if number == 1 else 0, 0,
            number == 1, False, [], number,
        )
    transparent_outputs_only = (
        empty["raw"][:20] + b"\x00\x01" + (73).to_bytes(8, "little", signed=True) + b"\x01\x51\x00\x00\x00"
    )
    expected["outputs-only-shielded"] = (
        transparent_outputs_only, 0, len(transparent_outputs_only), None, "no-inputs",
        0, 1, 0, 0, 0, False, False, [], None,
    )
    evidence = {}
    for identifier in SHIELDED_SHAPE_EVIDENCE_IDS:
        source, start, limit, use_site, source_class, inputs, outputs, spends, sapling_outputs, actions, sapling_tail, orchard_tail, previous, vector = expected[identifier]
        case = by_id[identifier]
        request = _signature(case, identifier)
        _require(case.get("family") == "zip244-shielded-source-shapes", f"{identifier}: shielded-use family differs")
        _require(request["sourceHex"] == source.hex() and request["start"] == start and request["limit"] == limit,
                 f"{identifier}: shielded source binding differs")
        _equal(request["signing"], {"target": "shielded", "inputIndex": None, "hashType": None,
                                    "previousOutputs": previous}, f"{identifier}.shielded context")
        if use_site is None:
            _require(case.get("metadata") is None, f"{identifier}: unexpected shielded-use metadata")
        else:
            metadata = {"useSite": use_site, "previousOutputCount": len(previous)}
            if vector is not None:
                metadata["vector"] = vector
            _equal(case.get("metadata"), metadata, f"{identifier}.metadata")
        tx = reference.parse(source, start, limit)
        _require(tx.stop == limit and reference.classification(tx) == source_class,
                 f"{identifier}: shielded decoded source classification differs")
        _require((len(tx.inputs), len(tx.outputs), len(tx.sapling_spends), len(tx.sapling_outputs), len(tx.orchard_actions))
                 == (inputs, outputs, spends, sapling_outputs, actions),
                 f"{identifier}: shielded decoded bundle shape differs")
        _require((tx.sapling_binding_sig is not None, tx.orchard_binding_sig is not None) == (sapling_tail, orchard_tail),
                 f"{identifier}: shielded authorization-tail shape differs")
        if source_class == "coinbase":
            _require(tx.inputs[0].outpoint == bytes(32) + b"\xff" * 4,
                     f"{identifier}: shielded dummy coinbase input differs")
        if use_site == "sapling-output-only":
            _require(not tx.sapling_spends and tx.sapling_outputs and tx.sapling_binding_sig is not None,
                     f"{identifier}: shielded Sapling output-only shape differs")
        if use_site == "orchard-action-binding":
            _require(tx.orchard_actions and tx.orchard_binding_sig is not None
                     and all(action.spend_auth_sig for action in tx.orchard_actions),
                     f"{identifier}: shielded Orchard authorization shape differs")
        evidence[identifier] = {
            "sourceSha256": hashlib.sha256(source).hexdigest(), "start": start, "limit": limit,
            "classification": source_class, "transparentInputs": inputs, "transparentOutputs": outputs,
            "saplingSpends": spends, "saplingOutputs": sapling_outputs, "orchardActions": actions,
            "saplingAuthorizationTail": sapling_tail, "orchardAuthorizationTail": orchard_tail,
            "previousOutputCount": len(previous), "sourceShape": use_site or "transparent-outputs-only",
        }
    return evidence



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




@lru_cache(maxsize=None)
def _authored_v5_cases(root: Path) -> dict[str, Json]:
    rows = {case["id"]: case for case in authored.cases(root)}
    required = set(_RAW_V5_KEYS) | set(_TYPED_NATIVE_V5_KEYS)
    _require(required <= set(rows), f"reviewed authored V5 anchors are missing {sorted(required - set(rows))}")
    return rows


def _previous_context(count: int, *, long_script: bool = False) -> list[Json]:
    scripts = [b"", b"\x51" * (253 if long_script else 3)]
    return [{"value": 41 + index * 10_000_003, "scriptPubKey": scripts[index % len(scripts)].hex()}
            for index in range(count)]


def required_case_ids(root: Path) -> set[str]:
    applicable, _ = _pinned_cell_inventory(root)
    frozen = {
        f"zip244-literal-{number:02d}-{'shielded' if slot == 'sighash-shielded' else slot}"
        for number, slot in applicable
    }
    return frozen | set(_STATIC_REQUIRED_CASE_IDS)


def required_wrong_block_ids() -> set[str]:
    return set(_REQUIRED_WRONG_BLOCK_IDS)


def missing_required_cases(root: Path, cases: list[Json],
                           wrong_blocks: list[tuple[Json, tuple[str, str]]]) -> set[str]:
    case_ids = {case.get("id") for case in cases}
    wrong_ids = {request.get("id") for request, _ in wrong_blocks if isinstance(request, dict)}
    return (required_case_ids(root) - case_ids) | (required_wrong_block_ids() - wrong_ids)


def _bound_request(case: Json, identifier: str, family: str, source: bytes, start: int, limit: int,
                   operation: str, signing: Json | None, *, occurrence: int = 0) -> Json:
    request = _request(case, identifier)
    _require(case.get("family") == family, f"{identifier}: semantic family differs")
    _require(request["sourceHex"] == source.hex() and request["start"] == start and request["limit"] == limit,
             f"{identifier}: reviewed source binding differs")
    _require(request["operation"] == operation and request["occurrence"] == occurrence,
             f"{identifier}: reviewed operation binding differs")
    _equal(request["signing"], signing, f"{identifier}.signing")
    _require((request["request"] is None) == (signing is None),
             f"{identifier}: reviewed signing association differs")
    return request


def _ordinary_source(root: Path) -> tuple[bytes, int, int]:
    case = _authored_v5_cases(root)["v5-asymmetric-multi"]
    return case["raw"], case["input"]["start"], case["input"]["limit"]


def _validate_hash_and_context(root: Path, by_id: dict[str, Json]) -> None:
    source, start, limit = _ordinary_source(root)
    previous = _previous_context(2, long_script=True)
    for tag in _INVALID_HASH_TAGS:
        identifier = f"zip244-invalid-hash-tag-{tag:03d}"
        request = _bound_request(by_id[identifier], identifier, "zip244-invalid-hash-tags", source, start, limit,
                                 "signature", {"target": "transparent", "inputIndex": 1, "hashType": tag,
                                               "previousOutputs": previous})
        _require(request["request"] == 17, f"{identifier}: invalid hash tag request association differs")
        _equal(by_id[identifier].get("metadata"), {"hashType": tag}, f"{identifier}.invalid hash tag metadata")
        _equal(by_id[identifier].get("expectedRefusal"),
               {"kind": "context", "code": "undefined-hash-type"}, f"{identifier}.expectedRefusal")
    for label, value in _UNUSUAL_HASH_TYPES:
        identifier = f"zip244-hash-type-{label}"
        request = _bound_request(by_id[identifier], identifier, "zip244-unusual-json-integers", source, start, limit,
                                 "signature", {"target": "transparent", "inputIndex": 1, "hashType": value,
                                               "previousOutputs": previous})
        _require(request["request"] == 17, f"{identifier}: hash-type width request association differs")
        _equal(by_id[identifier].get("metadata"), {"hashType": value}, f"{identifier}.metadata")
        _equal(by_id[identifier].get("expectedRefusal"),
               {"kind": "context", "code": "hash-type-width"}, f"{identifier}.expectedRefusal")
    for label, index in (("negative", -1), ("past-last", 2), ("json-boolean", True)):
        identifier = f"zip244-invalid-input-index-{label}"
        request = _bound_request(by_id[identifier], identifier, "zip244-invalid-context", source, start, limit,
                                 "signature", {"target": "transparent", "inputIndex": index, "hashType": 1,
                                               "previousOutputs": previous})
        _require(request["request"] == 17, f"{identifier}: input-index request association differs")
        _equal(by_id[identifier].get("metadata"), {"inputIndex": index}, f"{identifier}.metadata")
        _equal(by_id[identifier].get("expectedRefusal"),
               {"kind": "context", "code": "input-index"}, f"{identifier}.expectedRefusal")
    identifier = "zip244-invalid-previous-output-count"
    request = _bound_request(by_id[identifier], identifier, "zip244-invalid-context", source, start, limit,
                             "signature", {"target": "transparent", "inputIndex": 1, "hashType": 1,
                                           "previousOutputs": previous[:1]})
    _require(request["request"] == 17, f"{identifier}: context-count request association differs")
    _equal(by_id[identifier].get("metadata"),
           {"expectedPreviousOutputCount": 2, "actualPreviousOutputCount": 1}, f"{identifier}.metadata")
    _equal(by_id[identifier].get("expectedRefusal"),
           {"kind": "context", "code": "previous-output-count"}, f"{identifier}.expectedRefusal")


def _validate_previous_output_framing(root: Path, by_id: dict[str, Json]) -> None:
    vector = pinned.zebra_vectors(root)[5]
    for width in (252, 253):
        identifier = f"zip244-previous-script-compact-{width}"
        previous = [{"value": 101, "scriptPubKey": ""},
                    {"value": 202, "scriptPubKey": (b"\x51" * width).hex()}]
        request = _bound_request(by_id[identifier], identifier, "zip244-previous-output-framing",
                                 vector["tx"], 0, len(vector["tx"]), "signature",
                                 {"target": "transparent", "inputIndex": 1, "hashType": 1,
                                  "previousOutputs": previous})
        _require(request["request"] == 5 and len(bytes.fromhex(request["signing"]["previousOutputs"][1]["scriptPubKey"])) == width,
                 f"{identifier}: previous-output framing decoded width differs")
        _equal(by_id[identifier].get("metadata"),
               {"scriptPubKeyLength": width, "compactSizeLength": 1 if width == 252 else 3,
                "includesEmptyUnselectedScript": True}, f"{identifier}.previous-output framing metadata")
    outer = b"\xa9\x14" + bytes(range(20)) + b"\x87"
    redeem = b"\x52\x21" + b"\x11" * 33 + b"\x21" + b"\x22" * 33 + b"\x52\xae"
    identifier = "zip244-p2sh-outer-scriptpubkey"
    _bound_request(by_id[identifier], identifier, "zip244-script-distinction", vector["tx"], 0, len(vector["tx"]),
                   "signature", {"target": "transparent", "inputIndex": 1, "hashType": 1,
                                 "previousOutputs": [{"value": 101, "scriptPubKey": ""},
                                                     {"value": 202, "scriptPubKey": outer.hex()}]})
    _equal(by_id[identifier].get("metadata"),
           {"outerScriptPubKey": outer.hex(), "redeemScript": redeem.hex(),
            "scriptCode": (b"\x51" + redeem).hex(),
            "expectedRelation": "selected-input-commits-outer-scriptpubkey"}, f"{identifier}.metadata")


def _validate_raw_v5_cells(root: Path, by_id: dict[str, Json]) -> None:
    sources = _authored_v5_cases(root)
    for key in _RAW_V5_KEYS:
        source_case = sources[key]
        source, start, original_limit = source_case["raw"], source_case["input"]["start"], source_case["input"]["limit"]
        limit = source_case["expected"]["source"]["stop"] if source_case["expected"]["classification"] == "trailing" else original_limit
        identifier = f"zip244-raw-{key}"
        _bound_request(by_id[identifier], identifier, "zip244-raw-corpus", source, start, limit, "txid", None)
        _equal(by_id[identifier].get("metadata"),
               {"v5Case": key, "sourceClassification": source_case["expected"]["classification"],
                "originalLimit": original_limit, "provenance": source_case["provenance"]},
               f"{identifier}.metadata")
    source_case = sources["v5-prefix-preserves-selected-trailing"]
    identifier = "zip244-trailing-v5-prefix-preserves-selected-trailing"
    _bound_request(by_id[identifier], identifier, "zip244-trailing-source", source_case["raw"],
                   source_case["input"]["start"], source_case["input"]["limit"], "txid", None)
    _equal(by_id[identifier].get("expectedRefusal"), {"kind": "wire", "code": "trailing-bytes"},
           f"{identifier}.expectedRefusal")
    _equal(by_id[identifier].get("metadata"),
           {"v5Case": "v5-prefix-preserves-selected-trailing",
            "sourceStop": source_case["expected"]["source"]["stop"],
            "originalLimit": source_case["input"]["limit"]}, f"{identifier}.metadata")


def _flip(source: bytes, offset: int) -> bytes:
    changed = bytearray(source)
    changed[offset] ^= 1
    return bytes(changed)


def _validate_mutation_cells(root: Path, by_id: dict[str, Json]) -> None:
    source, start, limit = _ordinary_source(root)
    view = authored.parse_v5(source, start, limit)
    previous = _previous_context(2, long_script=True)
    for pool, item_key in (("sapling", "outputs"), ("orchard", "actions")):
        base = view[pool][item_key][0]["encryptedCiphertext"]["location"][0]
        for boundary in (51, 52, 563, 564, 579):
            identifier = f"zip244-{pool}-ciphertext-{boundary:03d}"
            offset = base + boundary
            _bound_request(by_id[identifier], identifier, "zip244-ciphertext-boundaries",
                           _flip(source, offset), start, limit, "txid", None)
            _equal(by_id[identifier].get("metadata"),
                   {"baseline": "v5-asymmetric-multi", "changedOffset": offset,
                    "expectedRelation": "txid-changes"}, f"{identifier}.ciphertext metadata")
            _require(base <= offset < base + len(view[pool][item_key][0]["encryptedCiphertext"]["wireHex"]) // 2,
                     f"{identifier}: ciphertext mutation lies outside selected ciphertext")
    fields = {
        "zip244-script-sig-auth-only": view["transparent"]["inputs"][0]["scriptSig"],
        "zip244-sapling-proof-auth-only": view["sapling"]["spends"][0]["proof"],
        "zip244-sapling-spend-authsig-auth-only": view["sapling"]["spends"][0]["spendAuthSig"],
        "zip244-sapling-output-proof-auth-only": view["sapling"]["outputs"][0]["proof"],
        "zip244-sapling-binding-auth-only": view["sapling"]["bindingSig"],
        "zip244-orchard-action-authsig-auth-only": view["orchard"]["actions"][0]["spendAuthSig"],
        "zip244-orchard-binding-auth-only": view["orchard"]["bindingSig"],
        "zip244-orchard-proof-auth-only": view["orchard"]["proof"],
    }
    for identifier, field in fields.items():
        offset = field["location"][0]
        changed = _flip(source, offset)
        _bound_request(by_id[identifier], identifier, "zip244-auth-exclusions", changed, start, limit, "txid", None)
        _equal(by_id[identifier].get("metadata"),
               {"baseline": "v5-asymmetric-multi", "changedOffset": offset,
                "expectedRelation": "txid-unchanged-auth-changes"
                if identifier != "zip244-orchard-proof-auth-only"
                else "txid-unchanged-auth-changes-proof-length-excluded"},
               f"{identifier}.authorization field metadata")
        _bound_request(by_id[f"{identifier}-authorization"], f"{identifier}-authorization",
                       "zip244-authorization-tree", changed, start, limit, "authorization", None)
        _bound_request(by_id[f"{identifier}-signature"], f"{identifier}-signature",
                       "zip244-authorization-tree", changed, start, limit, "signature",
                       {"target": "shielded", "inputIndex": None, "hashType": None,
                        "previousOutputs": previous})
    proof_length = view["orchard"]["proofLength"]["location"]
    identifier = "zip244-orchard-proof-length-excluded"
    _bound_request(by_id[identifier], identifier, "zip244-auth-framing", source, start, limit, "authorization", None)
    _equal(by_id[identifier].get("metadata"),
           {"excludedWireLocation": proof_length,
            "expectedRelation": "orchard-auth-input-excludes-proof-length-CompactSize"}, f"{identifier}.metadata")
    output_offset = view["transparent"]["outputs"][0]["value"]["location"][0]
    identifier = "zip244-transparent-output-effect"
    changed = _flip(source, output_offset)
    _bound_request(by_id[identifier], identifier, "zip244-effect-inclusions", changed, start, limit, "txid", None)
    _equal(by_id[identifier].get("metadata"),
           {"baseline": "v5-asymmetric-multi", "changedOffset": output_offset,
            "expectedRelation": "txid-changes-auth-unchanged"}, f"{identifier}.metadata")
    _bound_request(by_id[f"{identifier}-authorization"], f"{identifier}-authorization",
                   "zip244-authorization-tree", changed, start, limit, "authorization", None)


def _typed_native_declarations(root: Path) -> dict[str, Json]:
    sources = _authored_v5_cases(root)
    declarations = {}
    for key in _TYPED_NATIVE_V5_KEYS:
        native = sources[key].get("native")
        _require(isinstance(native, dict) and native.get("expectation") in {"success", "refused"}
                 and isinstance(native.get("basis"), str), f"{key}: reviewed native anchor differs")
        declaration = {"expectation": native["expectation"], "predicate": native["basis"],
                       "source": native.get("source")}
        if native["expectation"] == "refused":
            declaration["kind"] = "typed-reader"
        declarations[f"zip244-native-domain-{key}"] = declaration
    refused = {identifier.removeprefix("zip244-native-domain-") for identifier, declaration in declarations.items()
               if declaration["expectation"] == "refused"}
    _require(refused == _TYPED_REFUSAL_V5_KEYS, "reviewed typed-native refusal anchors differ")
    return declarations


def _validate_typed_native_cells(root: Path, by_id: dict[str, Json]) -> dict[str, Json]:
    sources = _authored_v5_cases(root)
    declarations = _typed_native_declarations(root)
    for identifier, declaration in declarations.items():
        key = identifier.removeprefix("zip244-native-domain-")
        source_case = sources[key]
        _bound_request(by_id[identifier], identifier, "zip244-native-domain", source_case["raw"],
                       source_case["input"]["start"], source_case["input"]["limit"], "txid", None)
        _equal(by_id[identifier].get("native"), declaration, f"{identifier}.typed native declaration")
        _equal(by_id[identifier].get("metadata"),
               {"nativePredicate": declaration["predicate"], "nativeSource": declaration["source"], "v5Case": key},
               f"{identifier}.typed native metadata")
    return declarations


def _validate_auxiliary_cells(root: Path, by_id: dict[str, Json]) -> None:
    sources = _authored_v5_cases(root)
    empty = sources["v5-presence-all-absent"]["raw"]
    output_only = empty[:20] + b"\x00\x01" + (73).to_bytes(8, "little", signed=True) + b"\x01\x51\x00\x00\x00"
    _bound_request(by_id["outputs-only-id"], "outputs-only-id", "zip244-effect-tree",
                   output_only, 0, len(output_only), "txid", None)
    _bound_request(by_id["outputs-only-shielded"], "outputs-only-shielded", "zip244-shielded-source-shapes",
                   output_only, 0, len(output_only), "signature",
                   {"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": []})
    _bound_request(by_id["nu5-empty-id"], "nu5-empty-id", "zip244-branch-format",
                   empty, 0, len(empty), "txid", None)
    nu62 = empty[:8] + (0x5437F330).to_bytes(4, "little") + empty[12:]
    _bound_request(by_id["nu62-empty-id"], "nu62-empty-id", "zip244-branch-format",
                   nu62, 0, len(nu62), "txid", None)
    mixed = sources["v5-mixed-v1-effective-v2-v3-v4-two-v5"]["blockTransactions"]
    v4 = bytes.fromhex(mixed[4]["wireHex"])
    v6 = (0x80000006).to_bytes(4, "little") + (0xD884B698).to_bytes(4, "little") + empty[8:]
    for label, source in (("v4", v4), ("v6", v6)):
        identifier = f"no-v5-digest-for-{label}"
        _bound_request(by_id[identifier], identifier, "zip244-branch-format", source, 0, len(source), "txid", None)
        _equal(by_id[identifier].get("expectedRefusal"), {"kind": "source", "code": "not-v5"},
               f"{identifier}.expectedRefusal")
    source, start, limit = _ordinary_source(root)
    previous = _previous_context(2, long_script=True)
    _bound_request(by_id["asymmetric-base-txid"], "asymmetric-base-txid", "zip244-authorization-tree",
                   source, start, limit, "txid", None)
    _bound_request(by_id["asymmetric-base-authorization"], "asymmetric-base-authorization",
                   "zip244-authorization-tree", source, start, limit, "authorization", None)
    _bound_request(by_id["asymmetric-base-signature"], "asymmetric-base-signature",
                   "zip244-authorization-tree", source, start, limit, "signature",
                   {"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": previous})
    embedded = sources["v5-nonzero-start-bounded-prefix"]
    identifier = "zip244-nonzero-source-occurrence"
    _bound_request(by_id[identifier], identifier, "zip244-source-occurrence", embedded["raw"],
                   embedded["input"]["start"], embedded["input"]["limit"], "txid", None, occurrence=9)
    _equal(by_id[identifier].get("metadata"),
           {"expectedRelation": "same-selected-wire-distinct-source-occurrence", "companionOccurrence": 0},
           f"{identifier}.metadata")
    _require(by_id[identifier]["request"]["occurrence"] == 9,
             f"{identifier}: reviewed source occurrence differs")
    for label, raw in (("no-inputs", empty), ("coinbase", pinned.zebra_vectors(root)[1]["tx"])):
        identifier = f"transparent-refused-{label}"
        _bound_request(by_id[identifier], identifier, "zip244-invalid-context", raw, 0, len(raw), "signature",
                       {"target": "transparent", "inputIndex": 0, "hashType": 1, "previousOutputs": []})
        _equal(by_id[identifier].get("expectedRefusal"), {"kind": "context", "code": "transparent-target"},
               f"{identifier}.expectedRefusal")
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
    missing = missing_required_cases(root, cases, wrong_blocks)
    _require(not missing, f"missing semantic cells {sorted(missing)}")
    _validate_hash_and_context(root, by_id)
    _validate_previous_output_framing(root, by_id)
    _validate_raw_v5_cells(root, by_id)
    _validate_mutation_cells(root, by_id)
    _validate_auxiliary_cells(root, by_id)
    shielded_shapes = _validate_shielded_use(root, by_id)
    typed_native = _validate_typed_native_cells(root, by_id)
    _validate_mixed_source(by_id, wrong_blocks)
    _require(tuple(pairs) == REQUIRED_DISTINGUISHING_PAIRS,
             "ZIP244 distinguishing pairs differ from the independently required ordered inventory")
    required = sorted(required_case_ids(root) | required_wrong_block_ids())
    return {"schemaVersion": 2, "inventory": "zip244-independent-source-bound-v2", **frozen_counts,
            "invalidSingleCells": len(_INVALID_SINGLE), "noncanonicalCompactCells": len(_NONCANONICAL_COMPACT),
            "sourceBindings": len(_MIXED_SPANS), "distinguishingPairs": len(REQUIRED_DISTINGUISHING_PAIRS),
            "requiredCases": required, "shieldedShapeEvidence": shielded_shapes,
            "typedNativeCases": typed_native}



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
