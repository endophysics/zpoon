"""Independent semantic inventory for the ordinary ZIP 229 digest gate.

This module deliberately does not import ``zip229_cases``.  Its required IDs,
source shapes, pair orientations, and native-domain predicates are authored
separately, so a self-consistent regenerated candidate fixture cannot satisfy
this inventory by changing its own labels or counts.
"""
from __future__ import annotations

from dataclasses import asdict
from hashlib import sha256
from typing import Any

import zip229_reference as reference

Json = dict[str, Any]
MAX_MONEY = 21_000_000 * 100_000_000
_FULL_NULL_OUTPOINT = b"\0" * 32 + b"\xff" * 4
_MAX_COINBASE_HEIGHT = (1 << 31) - 1



class InventoryError(ValueError):
    """The candidate fixture set is missing a reviewed source obligation."""


# Kept separately from zip229_cases.REQUIRED_CASE_IDS on purpose.
_REQUIRED_IDS = (
    "zip229-upstream-nu7-empty-txid", "zip229-upstream-nu7-empty-shielded",
    "zip229-empty-txid", "zip229-empty-auth", "zip229-empty-shielded",
    "zip229-transparent-only", "zip229-input-free-transparent-outputs-shielded",
    "zip229-coinbase-shielded-empty-previous", "zip229-coinbase-transparent-refused",
    "zip229-sapling-spend-only", "zip229-sapling-output-only", "zip229-sapling-both",
    "zip229-orchard-only", "zip229-ironwood-only", "zip229-dual-actions",
    "zip229-pool-identical-actions-unequal-counts", "zip229-all-pools", "zip229-all-pools-auth",
    "zip229-all-pools-shielded", "zip229-nonzero-prefix", "zip229-replaced-surroundings",
    "zip229-trailing-bytes", "zip229-occurrence-first", "zip229-occurrence-second",
    "zip229-occurrence-identical-first", "zip229-occurrence-identical-second",
    "zip229-anchor-sapling-txid", "zip229-anchor-sapling-auth", "zip229-anchor-sapling-signature",
    "zip229-anchor-orchard-txid", "zip229-anchor-orchard-auth", "zip229-anchor-orchard-signature",
    "zip229-anchor-ironwood-txid", "zip229-anchor-ironwood-auth", "zip229-anchor-ironwood-signature",
    "zip229-proof-auth-only-txid", "zip229-proof-auth-only-auth", "zip229-spend-sig-auth-only-txid",
    "zip229-spend-sig-auth-only-auth", "zip229-binding-auth-only-txid", "zip229-binding-auth-only-auth",
    "zip229-script-auth-only-txid", "zip229-script-auth-only-auth",
    "zip229-sapling-output-proof-auth-only-txid", "zip229-sapling-output-proof-auth-only-auth",
    "zip229-orchard-proof-auth-only-txid", "zip229-orchard-proof-auth-only-auth",
    "zip229-orchard-sig-auth-only-txid", "zip229-orchard-sig-auth-only-auth",
    "zip229-orchard-binding-auth-only-txid", "zip229-orchard-binding-auth-only-auth",
    "zip229-ironwood-proof-auth-only-txid", "zip229-ironwood-proof-auth-only-auth",
    "zip229-ironwood-sig-auth-only-txid", "zip229-ironwood-sig-auth-only-auth",
    "zip229-ironwood-binding-auth-only-txid", "zip229-ironwood-binding-auth-only-auth",
    "zip229-sapling-ciphertext-051", "zip229-sapling-ciphertext-052",
    "zip229-sapling-ciphertext-563", "zip229-sapling-ciphertext-564", "zip229-sapling-ciphertext-579",
    "zip229-orchard-ciphertext-051", "zip229-orchard-ciphertext-052",
    "zip229-orchard-ciphertext-563", "zip229-orchard-ciphertext-564", "zip229-orchard-ciphertext-579",
    "zip229-ironwood-ciphertext-051", "zip229-ironwood-ciphertext-052",
    "zip229-ironwood-ciphertext-563", "zip229-ironwood-ciphertext-564", "zip229-ironwood-ciphertext-579",
    "zip229-flags-disabled", "zip229-flags-bit2", "zip229-flags-high-bit", "zip229-balance-extrema",
    "zip229-raw-proof-zero-txid", "zip229-raw-proof-zero-auth",
    "zip229-raw-proof-short-txid", "zip229-raw-proof-short-auth",
    "zip229-raw-proof-long-txid", "zip229-raw-proof-long-auth",
    "zip229-reader-output-negative", "zip229-reader-output-zero", "zip229-reader-output-max-money",
    "zip229-reader-output-over-max-money", "zip229-reader-output-i64-max",
    "zip229-reader-coinbase-valid-min", "zip229-reader-coinbase-valid-max",
    "zip229-reader-coinbase-empty", "zip229-reader-coinbase-one-byte",
    "zip229-reader-coinbase-overlong", "zip229-reader-coinbase-noncanonical-0101",
    "zip229-reader-mixed-null-short", "zip229-reader-zero-hash-nonnull-outpoint",
    "zip229-h424-overmoney-transparent-prefix",
    "zip229-mode-all", "zip229-mode-none", "zip229-mode-single",
    "zip229-mode-acp-all", "zip229-mode-acp-none", "zip229-mode-acp-single",
    "zip229-mode-none-edited-output", "zip229-mode-single-edited-other-output",
    "zip229-mode-acp-all-edited-other-context", "zip229-mode-none-edited-sequence",
    "zip229-context-negative-hash", "zip229-context-wide-hash", "zip229-context-undefined-04",
    "zip229-context-index", "zip229-context-single-missing", "zip229-context-acp-single-missing",
    "zip229-context-previous-short", "zip229-context-previous-long", "zip229-context-value-low",
    "zip229-context-value-high", "zip229-context-target", "zip229-signed-previous-min",
    "zip229-signed-previous-negative", "zip229-signed-previous-zero", "zip229-signed-previous-max",
    "zip229-unknown-branch-raw", "zip229-v5-anchor-counterpath",
)


# These lists are consumed by the native dispatch rather than inferred from
# fixture labels. Reader refusals remain successful raw ZIP 229 evaluations.
REQUIRED_READER_POSITIVES = (
    "zip229-reader-output-zero",
    "zip229-reader-output-max-money",
    "zip229-reader-coinbase-valid-min",
    "zip229-reader-coinbase-valid-max",
    "zip229-reader-zero-hash-nonnull-outpoint",
)
REQUIRED_READER_REFUSALS = {
    "zip229-reader-output-negative": ("negative-transparent-output", "money-range"),
    "zip229-reader-output-over-max-money": ("transparent-output-above-max-money", "money-range"),
    "zip229-reader-output-i64-max": ("transparent-output-above-max-money", "money-range"),
    "zip229-reader-coinbase-empty": ("coinbase-script-too-short", "coinbase-script-length"),
    "zip229-reader-coinbase-one-byte": ("coinbase-script-too-short", "coinbase-script-length"),
    "zip229-reader-coinbase-overlong": ("coinbase-script-too-long", "coinbase-script-length"),
    "zip229-reader-coinbase-noncanonical-0101": ("coinbase-height-noncanonical", "coinbase-height"),
    "zip229-reader-mixed-null-short": ("coinbase-script-too-short", "coinbase-script-length"),
    "zip229-h424-overmoney-transparent-prefix": ("transparent-output-above-max-money", "money-range"),
}

_REQUIRED_GROUPS = {
    "upstream-fixed": ("zip229-upstream-nu7-empty-txid", "zip229-upstream-nu7-empty-shielded"),
    "presence": (
        "zip229-empty-txid", "zip229-empty-auth", "zip229-empty-shielded",
        "zip229-transparent-only", "zip229-input-free-transparent-outputs-shielded",
        "zip229-coinbase-shielded-empty-previous", "zip229-coinbase-transparent-refused",
        "zip229-sapling-spend-only", "zip229-sapling-output-only", "zip229-sapling-both",
        "zip229-orchard-only", "zip229-ironwood-only", "zip229-dual-actions",
        "zip229-pool-identical-actions-unequal-counts", "zip229-all-pools",
        "zip229-all-pools-auth", "zip229-all-pools-shielded",
    ),
    "interval-occurrence": ("zip229-nonzero-prefix", "zip229-replaced-surroundings",
                            "zip229-trailing-bytes", "zip229-occurrence-first",
                            "zip229-occurrence-second", "zip229-occurrence-identical-first",
                            "zip229-occurrence-identical-second"),
    "anchors": ("zip229-anchor-sapling-txid", "zip229-anchor-sapling-auth", "zip229-anchor-sapling-signature",
                "zip229-anchor-orchard-txid", "zip229-anchor-orchard-auth", "zip229-anchor-orchard-signature",
                "zip229-anchor-ironwood-txid", "zip229-anchor-ironwood-auth", "zip229-anchor-ironwood-signature",
                "zip229-v5-anchor-counterpath"),
    "opaque-auth": (
        "zip229-proof-auth-only-txid", "zip229-proof-auth-only-auth",
        "zip229-spend-sig-auth-only-txid", "zip229-spend-sig-auth-only-auth",
        "zip229-binding-auth-only-txid", "zip229-binding-auth-only-auth",
        "zip229-script-auth-only-txid", "zip229-script-auth-only-auth",
        "zip229-sapling-output-proof-auth-only-txid", "zip229-sapling-output-proof-auth-only-auth",
        "zip229-orchard-proof-auth-only-txid", "zip229-orchard-proof-auth-only-auth",
        "zip229-orchard-sig-auth-only-txid", "zip229-orchard-sig-auth-only-auth",
        "zip229-orchard-binding-auth-only-txid", "zip229-orchard-binding-auth-only-auth",
        "zip229-ironwood-proof-auth-only-txid", "zip229-ironwood-proof-auth-only-auth",
        "zip229-ironwood-sig-auth-only-txid", "zip229-ironwood-sig-auth-only-auth",
        "zip229-ironwood-binding-auth-only-txid", "zip229-ironwood-binding-auth-only-auth",
    ),
    "ciphertexts": tuple(f"zip229-{pool}-ciphertext-{offset:03d}"
                          for pool in ("sapling", "orchard", "ironwood")
                          for offset in (51, 52, 563, 564, 579)),
    "raw-flags-balances": ("zip229-flags-disabled", "zip229-flags-bit2", "zip229-flags-high-bit",
                           "zip229-balance-extrema"),
    "raw-proof-length": ("zip229-raw-proof-zero-txid", "zip229-raw-proof-zero-auth",
                         "zip229-raw-proof-short-txid", "zip229-raw-proof-short-auth",
                         "zip229-raw-proof-long-txid", "zip229-raw-proof-long-auth"),
    "typed-reader-boundaries": (
        "zip229-reader-output-negative", "zip229-reader-output-zero", "zip229-reader-output-max-money",
        "zip229-reader-output-over-max-money", "zip229-reader-output-i64-max",
        "zip229-reader-coinbase-valid-min", "zip229-reader-coinbase-valid-max",
        "zip229-reader-coinbase-empty", "zip229-reader-coinbase-one-byte",
        "zip229-reader-coinbase-overlong", "zip229-reader-coinbase-noncanonical-0101",
        "zip229-reader-mixed-null-short", "zip229-reader-zero-hash-nonnull-outpoint",
        "zip229-h424-overmoney-transparent-prefix",
    ),
    "transparent-modes": ("zip229-mode-all", "zip229-mode-none", "zip229-mode-single",
                          "zip229-mode-acp-all", "zip229-mode-acp-none", "zip229-mode-acp-single",
                          "zip229-mode-none-edited-output", "zip229-mode-single-edited-other-output",
                          "zip229-mode-acp-all-edited-other-context", "zip229-mode-none-edited-sequence"),
    "checked-context": ("zip229-coinbase-transparent-refused", "zip229-context-negative-hash",
                        "zip229-context-wide-hash", "zip229-context-undefined-04", "zip229-context-index",
                        "zip229-context-single-missing", "zip229-context-acp-single-missing",
                        "zip229-context-previous-short", "zip229-context-previous-long", "zip229-context-value-low",
                        "zip229-context-value-high", "zip229-context-target"),
    "signed-previous": ("zip229-signed-previous-min", "zip229-signed-previous-negative",
                        "zip229-signed-previous-zero", "zip229-signed-previous-max"),
    "branch": ("zip229-unknown-branch-raw",),
}

_OPAQUE_FIELDS = {
    "proof-auth-only": ("sapling_spends", 0, "proof"),
    "spend-sig-auth-only": ("sapling_spends", 0, "spend_auth_sig"),
    "binding-auth-only": ("sapling_binding_sig",),
    "script-auth-only": ("inputs", 0, "script_sig_field"),
    "sapling-output-proof-auth-only": ("sapling_outputs", 0, "proof"),
    "orchard-proof-auth-only": ("orchard", "proof"),
    "orchard-sig-auth-only": ("orchard", "actions", 0, "spend_auth_sig"),
    "orchard-binding-auth-only": ("orchard", "binding_sig"),
    "ironwood-proof-auth-only": ("ironwood", "proof"),
    "ironwood-sig-auth-only": ("ironwood", "actions", 0, "spend_auth_sig"),
    "ironwood-binding-auth-only": ("ironwood", "binding_sig"),
}
_ANCHOR_FIELDS = {"sapling": ("sapling_anchor",), "orchard": ("orchard", "anchor"),
                  "ironwood": ("ironwood", "anchor")}
_MODE_FIELDS = {
    "none-edited-output": ("none", {("outputs", 0, "wire"), ("outputs", 0, "value")}, set(), "same"),
    "single-edited-other-output": ("single", {("outputs", 0, "wire"), ("outputs", 0, "value")}, set(), "same"),
    "acp-all-edited-other-context": ("acp-all", set(),
                                    {("previousOutputs", 0, "value"), ("previousOutputs", 0, "scriptPubKey")}, "same"),
    "none-edited-sequence": ("none", {("inputs", 0, "sequence")}, set(), "changed"),
}


def _relation(label: str, left: str, right: str, operation: str, outcome: str) -> Json:
    return {"id": label, "left": f"zip229-{left}", "right": f"zip229-{right}",
            "operation": operation, "expectDigest": outcome}


_RELATION_GROUPS = (
    *(_relation(f"{pool}-anchor-{role}", base, f"anchor-{pool}-{role}", operation, outcome)
      for pool in _ANCHOR_FIELDS
      for role, base, operation, outcome in (
          ("txid", "all-pools", "txid", "same"),
          ("auth", "all-pools-auth", "authorization", "changed"),
          ("signature", "all-pools-shielded", "signature", "same"),
      )),
    *(_relation(f"{stem}-{role}", base, f"{stem}-{role}", operation, outcome)
      for stem in _OPAQUE_FIELDS for role, base, operation, outcome in (
          ("txid", "all-pools", "txid", "same"), ("auth", "all-pools-auth", "authorization", "changed"),
      )),
    *(_relation(identifier.removeprefix("zip229-"), "all-pools", identifier.removeprefix("zip229-"), "txid", "changed")
      for identifier in _REQUIRED_GROUPS["ciphertexts"]),
    *(_relation(f"mode-{label}", f"mode-{base}", f"mode-{label}", "signature", outcome)
      for label, (base, _, _, outcome) in _MODE_FIELDS.items()),
    _relation("surrounding-bytes", "nonzero-prefix", "replaced-surroundings", "txid", "same"),
    {"id": "proof-zero-short-txid", "left": "zip229-raw-proof-zero-txid", "right": "zip229-raw-proof-short-txid",
     "operation": "txid", "expectDigest": "same"},
    {"id": "proof-short-long-txid", "left": "zip229-raw-proof-short-txid", "right": "zip229-raw-proof-long-txid",
     "operation": "txid", "expectDigest": "same"},
    {"id": "proof-zero-short-auth", "left": "zip229-raw-proof-zero-auth", "right": "zip229-raw-proof-short-auth",
     "operation": "authorization", "expectDigest": "changed"},
    {"id": "proof-short-long-auth", "left": "zip229-raw-proof-short-auth", "right": "zip229-raw-proof-long-auth",
     "operation": "authorization", "expectDigest": "changed"},
    {"id": "mode-all-none-outputs", "left": "zip229-mode-all", "right": "zip229-mode-none",
     "operation": "signature", "expectDigest": "changed", "distinguishes": "outputs"},
    {"id": "mode-all-single-outputs", "left": "zip229-mode-all", "right": "zip229-mode-single",
     "operation": "signature", "expectDigest": "changed", "distinguishes": "single-output"},
    {"id": "mode-all-acp-context", "left": "zip229-mode-all", "right": "zip229-mode-acp-all",
     "operation": "signature", "expectDigest": "changed", "distinguishes": "prevouts-amounts-scripts-sequences"},
)

_UPSTREAM_SOURCE = "0600008098b684d8d90a19770000000001000000000000000000"
_UPSTREAM_DIGEST = "78296c68a370c2e1f058d997c81c7b011c4562c52fc5ca2994ad59cd179fbe9e"
_NU63_BRANCH = 0x37A5165B
_NU7_BRANCH = 0x77190AD9
_REVIEWED_SYNTHETIC_DIGESTS = {
    "zip229-all-pools": "38f48c6c86e8e9b67894a63e9a3ef3edeae02147758912b62f0b2a2a020f8b6c",
    "zip229-anchor-sapling-auth": "73381af045d98e1a76116cc131bce09c8e98f3bf6771429f3b3375d0072dad83",
    "zip229-anchor-sapling-signature": "b76b036d55beb03ea0ffa350bbd0b5182611ca2f5e21f3e4687148e59534c010",
    "zip229-mode-all": "c5bc7d696ac847c2c32e18dcb07ddb7438f7fffa747649c7d1a4054857dd6914",
}
_H424_HEADER = bytes.fromhex("0600008098b684d85b16a53700000000d0010000")
_H424_SUFFIX_SHA256 = "49f79fe99fdf49573a729485aa8dd4562f9538e42f9eb18777c678a26d0b6d4b"
_H424_TYPED_SUFFIX = {
    "height": 424,
    "transactionIndex": 1,
    "transactionLocation": [1592, 16742],
    "blockSha256": "2a620505b86d0f805c9a51d3688c31b0fa9b9e6d11b43d7eaf17e1996da957dc",
    "transactionSha256": "8211bb0757e3efccf2b402650412dfecbe7d1c28de384e7f2960442cb695a1b1",
    "manifestSha256": "adb0058bcb62d54745d1971e4033b09a87eae1700c8378c01d6146d983210665",
    "indexSha256": "a36723c2b93738aad13cc188eaafa899df49577c8b8008139506267adac4d0cf",
    "originalShieldedSuffixLocation": [1614, 16742],
    "suffixSha256": _H424_SUFFIX_SHA256,
    "sourceKind": "H424-immutable-suffix-authored-transparent-prefix",
    "transparentInputs": 2,
    "transparentOutputs": 2,
}





def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise InventoryError(detail)


def _strict_equal(actual: object, expected: object, label: str) -> None:
    if type(actual) is not type(expected):
        raise InventoryError(f"{label}: type differs")
    if isinstance(actual, dict):
        _require(set(actual) == set(expected), f"{label}: keys differ")
        for key in actual:
            _strict_equal(actual[key], expected[key], f"{label}.{key}")
    elif isinstance(actual, list):
        _require(len(actual) == len(expected), f"{label}: length differs")
        for index, (left, right) in enumerate(zip(actual, expected, strict=True)):
            _strict_equal(left, right, f"{label}[{index}]")
    elif actual != expected:
        raise InventoryError(f"{label}: value differs")


def required_case_ids() -> set[str]:
    """Return the fixed semantic IDs, independent of candidate rows."""
    return set(_REQUIRED_IDS)


def required_groups() -> dict[str, tuple[str, ...]]:
    """Return reviewed required groups without exposing mutable internal values."""
    return dict(_REQUIRED_GROUPS)


def relation_groups() -> list[Json]:
    """Return independent observed-pair contracts for the ordinary gate."""
    return [dict(entry) for entry in _RELATION_GROUPS]


def _request(row: Json) -> Json:
    request = row.get("request")
    expected = {"id", "job", "occurrence", "request", "sourceHex", "start", "limit", "operation", "signing"}
    _require(isinstance(request, dict) and set(request) == expected, f"{row.get('id')}: request shape differs")
    _require(request["id"] == row.get("id"), f"{row.get('id')}: request ID is not bound")
    return request


def _answer(row: Json) -> Json | tuple[str, str]:
    request = _request(row)
    try:
        answer = reference.evaluate(request)
    except reference.ReferenceError as error:
        expected = {"kind": error.kind, "code": error.code}
        _strict_equal(row.get("expectedRefusal"), expected, f"{row['id']}.expectedRefusal")
        _require("expected" not in row, f"{row['id']}: refused request also has digest expectation")
        return error.kind, error.code
    expected = {"classification": answer["classification"], "digest": answer["digest"],
                "domain": {"rootStage": answer["tree"]["stage"],
                           "personalization": answer["tree"]["personalization"]}}
    _strict_equal(row.get("expected"), expected, f"{row['id']}.expected")
    _require("expectedRefusal" not in row, f"{row['id']}: accepted request has refusal expectation")
    return answer


def _transaction(row: Json) -> reference.V6Transaction:
    request = _request(row)
    source = bytes.fromhex(request["sourceHex"])
    return reference.parse(source, request["start"], request["limit"])


def _shape(tx: reference.V6Transaction) -> tuple[int, int, int, int, int, int]:
    return (len(tx.inputs), len(tx.outputs), len(tx.sapling_spends), len(tx.sapling_outputs),
            len(tx.orchard.actions), len(tx.ironwood.actions))


def _node(tree: Json, stage: str) -> Json:
    if tree["stage"] == stage:
        return tree
    for child in tree["children"]:
        try:
            return _node(child, stage)
        except LookupError:
            pass
    raise LookupError(stage)


def _input(tree: Json, stage: str) -> bytes:
    return bytes.fromhex(_node(tree, stage)["input"])


def _active_proof_is_canonical(component: reference.Component) -> bool:
    if not component.actions:
        return True
    # The V6 typed reader's source shape admits the Orchard proof size for the
    # action cardinality; this is a parser/API property, not a row label.
    return component.proof is not None and len(component.proof) == 2720 + 2272 * len(component.actions)
def _compact_at(source: bytes, at: int, limit: int) -> tuple[int, int]:
    if at >= limit:
        raise ValueError("CompactSize is missing")
    marker = source[at]
    at += 1
    if marker < 253:
        return marker, at
    width = {253: 2, 254: 4, 255: 8}[marker]
    if at > limit - width:
        raise ValueError("CompactSize is truncated")
    value = int.from_bytes(source[at:at + width], "little")
    if value < {2: 253, 4: 65_536, 8: 4_294_967_296}[width]:
        raise ValueError("CompactSize is noncanonical")
    return value, at + width


def _transparent_suffix_start(source: bytes, start: int, limit: int) -> int:
    at = start + 20
    inputs, at = _compact_at(source, at, limit)
    for _ in range(inputs):
        if at > limit - 36:
            raise ValueError("transparent input outpoint is truncated")
        at += 36
        script, at = _compact_at(source, at, limit)
        if at > limit - script - 4:
            raise ValueError("transparent input body is truncated")
        at += script + 4
    outputs, at = _compact_at(source, at, limit)
    for _ in range(outputs):
        if at > limit - 8:
            raise ValueError("transparent output value is truncated")
        at += 8
        script, at = _compact_at(source, at, limit)
        if at > limit - script:
            raise ValueError("transparent output script is truncated")
        at += script
    return at


def _transparent_output_exclusion(tx: reference.V6Transaction) -> tuple[str, str] | None:
    """Return the production typed-amount boundary missed by raw signed i64 parsing."""
    for output in tx.outputs:
        value = int.from_bytes(output.value, "little", signed=True)
        if value < 0:
            return "negative-transparent-output", "money-range"
        if value > MAX_MONEY:
            return "transparent-output-above-max-money", "money-range"
    return None


def _canonical_coinbase_height(height: int) -> bytes:
    if height == 0:
        return b"\0"
    if 1 <= height <= 16:
        return bytes((0x50 + height,))
    payload = height.to_bytes((height.bit_length() + 7) // 8, "little")
    if payload[-1] & 0x80:
        payload += b"\0"
    return bytes((len(payload),)) + payload


def _coinbase_script_exclusion(field: bytes) -> tuple[str, str] | None:
    """Production non-genesis height encoding for a fully null outpoint."""
    try:
        script_len, at = _compact_at(field, 0, len(field))
    except ValueError:
        return "coinbase-script-field", "coinbase-script"
    if at + script_len != len(field):
        return "coinbase-script-field", "coinbase-script"
    script = field[at:]
    if len(script) < 2:
        return "coinbase-script-too-short", "coinbase-script-length"
    if len(script) > 100:
        return "coinbase-script-too-long", "coinbase-script-length"
    first = script[0]
    if 0x51 <= first <= 0x60:
        height, prefix_len = first - 0x50, 1
    elif 1 <= first <= 5:
        prefix_len = 1 + first
        if len(script) < prefix_len:
            return "coinbase-height-truncated", "coinbase-height"
        height = int.from_bytes(script[1:prefix_len], "little")
    else:
        return "coinbase-height-prefix", "coinbase-height"
    if script[:prefix_len] != _canonical_coinbase_height(height):
        return "coinbase-height-noncanonical", "coinbase-height"
    if height > _MAX_COINBASE_HEIGHT:
        return "coinbase-height-out-of-range", "coinbase-height"
    return None


def _h424_typed_transparent_prefix(source: bytes, start: int, limit: int,
                                   tx: reference.V6Transaction) -> bool:
    try:
        suffix_start = _transparent_suffix_start(source, start, limit)
    except ValueError:
        return False
    return (source[start:start + 20] == _H424_HEADER
            and sha256(source[suffix_start:limit]).hexdigest() == _H424_SUFFIX_SHA256
            and reference.classification(tx) == "ordinary"
            and len(tx.inputs) == len(tx.outputs) == 2
            and len(tx.orchard.actions) == 2 and len(tx.ironwood.actions) == 1
            and all(item.outpoint[:32] != b"\0" * 32 for item in tx.inputs))


def _h424_typed_splice(source: bytes, start: int, limit: int, tx: reference.V6Transaction) -> bool:
    return (_h424_typed_transparent_prefix(source, start, limit, tx)
            and _transparent_output_exclusion(tx) is None)




def native_eligibility(request: Json) -> Json:
    """Classify native digest applicability from decoded source properties alone.

    The result names a *typed digest-domain* exclusion, not a consensus verdict.
    In particular raw proof bytes and signed values still receive reference and
    Lean comparisons even when native production observation is inapplicable.
    """
    try:
        source = bytes.fromhex(request["sourceHex"])
        tx = reference.parse(source, request["start"], request["limit"])
    except (KeyError, TypeError, ValueError, reference.ReferenceError) as error:
        code = error.code if isinstance(error, reference.ReferenceError) else "source-shape"
        return {"applicable": False, "basis": "source-refusal", "nativeExclusion": code}
    if tx.stop != request["limit"]:
        return {"applicable": False, "basis": "trailing-source-bytes", "nativeExclusion": "trailing-bytes"}

    branch = int.from_bytes(tx.branch, "little")
    if branch not in (_NU63_BRANCH, _NU7_BRANCH):
        return {"applicable": False, "basis": "unknown-consensus-branch", "nativeExclusion": "branch"}

    amount_exclusion = _transparent_output_exclusion(tx)
    if amount_exclusion is not None:
        basis, native_exclusion = amount_exclusion
        return {"applicable": False, "basis": basis, "nativeExclusion": native_exclusion}
    # Production checks every fully null outpoint, even when the complete
    # transaction isn't classified as a coinbase. A zero hash alone isn't null.
    for item in tx.inputs:
        if item.outpoint == _FULL_NULL_OUTPOINT:
            coinbase_exclusion = _coinbase_script_exclusion(item.script_sig_field)
            if coinbase_exclusion is not None:
                basis, native_exclusion = coinbase_exclusion
                return {"applicable": False, "basis": basis, "nativeExclusion": native_exclusion}
    if reference.classification(tx) == "coinbase" and tx.sapling_spends:
        return {"applicable": False, "basis": "coinbase-with-sapling-spends", "nativeExclusion": "coinbase-sapling-spends"}
    for pool, component in (("orchard", tx.orchard), ("ironwood", tx.ironwood)):
        if component.flags is not None and component.flags[0] & 0xF8:
            return {"applicable": False, "basis": f"{pool}-reserved-flag-bits", "nativeExclusion": "flags"}
        if not _active_proof_is_canonical(component):
            return {"applicable": False, "basis": f"{pool}-proof-length", "nativeExclusion": "proof-length"}
    if _h424_typed_splice(source, request["start"], request["limit"], tx):
        return {"applicable": True, "basis": "h424-authenticated-multipool-suffix", "nativeExclusion": None}
    if tx.sapling_spends or tx.sapling_outputs or tx.orchard.actions or tx.ironwood.actions:
        # The authored raw source witnesses preserve arbitrary opaque bytes.  A
        # native typed decoder has additional point/scalar encodings that this
        # bounded raw parser intentionally does not bless without an immutable
        # genuine source receipt.
        return {"applicable": False, "basis": "opaque-typed-fields-unqualified",
                "nativeExclusion": "field-encoding"}
    return {"applicable": True, "basis": "known-v6-typed-digest-domain", "nativeExclusion": None}


def _validate_upstream(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    for identifier in _REQUIRED_GROUPS["upstream-fixed"]:
        row = by_id[identifier]
        request = _request(row)
        _require(request["sourceHex"] == _UPSTREAM_SOURCE and request["start"] == 0 and request["limit"] == 26,
                 f"{identifier}: frozen upstream source binding differs")
        _strict_equal({key: row.get("provenance", {}).get(key) for key in ("kind", "origin", "sourceSha256")},
                      {"kind": "frozen-upstream-literal",
                       "origin": "zcash_primitives 0.31.0 src/transaction/tests.rs:37-98",
                       "sourceSha256": "2213f6f74f19b08bcc44bc32670400218924df77cfb27aac89ee72ba9e7bbd0c"},
                      f"{identifier}.upstream provenance")
        _strict_equal(row.get("literal"), {"digest": _UPSTREAM_DIGEST,
                                              "source": "zcash_primitives 0.31.0 src/transaction/tests.rs:37-98"},
                      f"{identifier}.literal")
        answer = answers[identifier]
        _require(isinstance(answer, dict) and answer["digest"] == _UPSTREAM_DIGEST,
                 f"{identifier}: frozen upstream hash differs")
    signature = _request(by_id["zip229-upstream-nu7-empty-shielded"])
    _strict_equal(signature["signing"], {"target": "shielded", "inputIndex": None, "hashType": None,
                                           "previousOutputs": []}, "upstream-shielded.signing")


def _validate_presence(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    expected = {
        "zip229-empty-txid": (0, 0, 0, 0, 0, 0),
        "zip229-transparent-only": (1, 1, 0, 0, 0, 0),
        "zip229-input-free-transparent-outputs-shielded": (0, 1, 0, 0, 0, 0),
        "zip229-coinbase-shielded-empty-previous": (1, 0, 0, 0, 0, 0),
        "zip229-sapling-spend-only": (0, 0, 1, 0, 0, 0),
        "zip229-sapling-output-only": (0, 0, 0, 1, 0, 0),
        "zip229-sapling-both": (0, 0, 1, 1, 0, 0),
        "zip229-orchard-only": (0, 0, 0, 0, 1, 0),
        "zip229-ironwood-only": (0, 0, 0, 0, 0, 1),
        "zip229-dual-actions": (0, 0, 0, 0, 1, 2),
        "zip229-pool-identical-actions-unequal-counts": (0, 0, 0, 0, 1, 2),
        "zip229-all-pools": (2, 2, 2, 2, 2, 1),
    }
    for identifier, shape in expected.items():
        _require(_shape(_transaction(by_id[identifier])) == shape, f"{identifier}: raw source shape differs")
    empty = _transaction(by_id["zip229-empty-txid"])
    _require(empty.stop - empty.start == 26 and not empty.ironwood.actions,
             "empty V6 no longer has the physical Ironwood zero count")
    output_only = _transaction(by_id["zip229-sapling-output-only"])
    _require(output_only.sapling_anchor is None and output_only.sapling_value_balance is not None,
             "output-only Sapling anchor or balance semantics differ")
    input_free = _transaction(by_id["zip229-input-free-transparent-outputs-shielded"])
    _require(not input_free.inputs and len(input_free.outputs) == 1,
             "input-free transparent-output source shape differs")
    coinbase = _transaction(by_id["zip229-coinbase-shielded-empty-previous"])
    _require(len(coinbase.inputs) == 1 and coinbase.inputs[0].outpoint == b"\0" * 32 + b"\xff" * 4,
             "fully-null coinbase outpoint differs")
    _strict_equal(_request(by_id["zip229-coinbase-shielded-empty-previous"])["signing"], {
        "target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": [],
    }, "coinbase shielded empty context")
    identical = _transaction(by_id["zip229-pool-identical-actions-unequal-counts"])
    payload = lambda action: (action.cv, action.nullifier, action.rk, action.cmx, action.ephemeral_key,
                              action.encrypted_ciphertext, action.out_ciphertext)
    _require(len(identical.orchard.actions) == 1 and len(identical.ironwood.actions) == 2
             and payload(identical.orchard.actions[0]) == payload(identical.ironwood.actions[0])
             == payload(identical.ironwood.actions[1]),
             "byte-identical action payload or unequal pool counts differ")
    for identifier in ("zip229-empty-txid", "zip229-empty-auth", "zip229-empty-shielded"):
        answer = answers[identifier]
        _require(isinstance(answer, dict), f"{identifier}: empty positive refused")
    root = answers["zip229-all-pools"]
    assert isinstance(root, dict)
    _require([child["stage"] for child in root["tree"]["children"]] ==
             ["v5Header", "v5Transparent", "v5Sapling", "v6Orchard", "v6Ironwood"],
             "V6 txid root does not retain five ordered children")
    empty_auth = answers["zip229-empty-auth"]
    empty_signature = answers["zip229-empty-shielded"]
    assert isinstance(empty_auth, dict) and isinstance(empty_signature, dict)
    _require([child["stage"] for child in empty_auth["tree"]["children"]] ==
             ["v5AuthTransparent", "v6AuthSapling", "v6AuthOrchard", "v6AuthIronwood"],
             "V6 authorization root does not retain Ironwood child")
    _require([child["stage"] for child in empty_signature["tree"]["children"]] ==
             ["v5Header", "v5Transparent", "v5Sapling", "v6Orchard", "v6Ironwood"],
             "V6 signature effect root does not retain Ironwood child")


def _deltas(left: object, right: object, path: tuple = ()) -> set[tuple]:
    if left == right:
        return set()
    if isinstance(left, dict) and isinstance(right, dict) and left.keys() == right.keys():
        return {delta for key in left for delta in _deltas(left[key], right[key], (*path, key))}
    if isinstance(left, (list, tuple)) and type(left) is type(right) and len(left) == len(right):
        return {delta for i, (a, b) in enumerate(zip(left, right, strict=True))
                for delta in _deltas(a, b, (*path, i))}
    return {path}


def _fields(row: Json) -> Json:
    fields = asdict(_transaction(row))
    fields.pop("start")
    fields.pop("stop")
    return fields


def _validate_interval_occurrence(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    prefix = _request(by_id["zip229-nonzero-prefix"])
    _require(prefix["start"] > 0 and prefix["limit"] < len(bytes.fromhex(prefix["sourceHex"])),
             "nonzero-prefix lacks surrounding bounded bytes")
    replacement = _request(by_id["zip229-replaced-surroundings"])
    _require(replacement["start"] == prefix["start"] and replacement["limit"] == prefix["limit"] and
             replacement["sourceHex"] != prefix["sourceHex"] and
             replacement["sourceHex"][2 * prefix["start"]:2 * prefix["limit"]] ==
             prefix["sourceHex"][2 * prefix["start"]:2 * prefix["limit"]],
             "replacement must preserve exactly the selected interval while changing surrounding bytes")
    _strict_equal(answers["zip229-trailing-bytes"], ("wire", "trailing-bytes"), "trailing-bytes refusal")
    trailing = _request(by_id["zip229-trailing-bytes"])
    upstream = _request(by_id["zip229-upstream-nu7-empty-txid"])
    _require(trailing["sourceHex"] == upstream["sourceHex"] + "a5a6" and
             trailing["start"] == upstream["start"] == 0 and trailing["limit"] == upstream["limit"] + 2,
             "trailing-bytes witness must extend the fixed native-positive V6 interval")
    first, second = _request(by_id["zip229-occurrence-first"]), _request(by_id["zip229-occurrence-second"])
    _require(first["sourceHex"] == second["sourceHex"] and first["occurrence"] != second["occurrence"]
             and first["start"] != second["start"], "distinct V6 occurrences collapsed")
    first, second = _request(by_id["zip229-occurrence-identical-first"]), _request(by_id["zip229-occurrence-identical-second"])
    _require(first["sourceHex"] == second["sourceHex"] and first["occurrence"] != second["occurrence"],
             "identical occurrence request bindings collapsed")
    _require(bytes.fromhex(first["sourceHex"])[first["start"]:first["limit"]]
             == bytes.fromhex(second["sourceHex"])[second["start"]:second["limit"]],
             "identical occurrence wires differ")


def _validate_anchors(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    base = by_id["zip229-all-pools"]
    base_fields = _fields(base)
    auth = by_id["zip229-all-pools-auth"]
    shielded = by_id["zip229-all-pools-shielded"]
    _require(_fields(auth) == _fields(shielded) == base_fields, "anchor comparison baselines disagree")
    for pool, field in _ANCHOR_FIELDS.items():
        for operation in ("txid", "auth", "signature"):
            altered = by_id[f"zip229-anchor-{pool}-{operation}"]
            _require(_deltas(base_fields, _fields(altered)) == {field},
                     f"{altered['id']}: not an isolated {pool} anchor change")
        anchor = _transaction(by_id[f"zip229-anchor-{pool}-auth"])
        moved = anchor.sapling_anchor if pool == "sapling" else getattr(anchor, pool).anchor
        observed = answers[f"zip229-anchor-{pool}-auth"]
        _require(isinstance(observed, dict) and moved is not None and
                 _input(observed["tree"], f"v6Auth{pool.title()}").endswith(moved),
                 f"{pool}: the original anchor is not the final authorization field")
        _strict_equal(_request(by_id[f"zip229-anchor-{pool}-signature"])["signing"],
                      _request(shielded)["signing"], f"{pool}: fixed signing context")
    counterpath = by_id["zip229-v5-anchor-counterpath"]
    expected = counterpath.get("expected")
    _require(isinstance(expected, dict) and expected.get("counterpath") == "v5-anchor-remains-effecting"
             and expected.get("baselineSourceHex") != expected.get("mutationSourceHex"),
             "separate V5 positive anchor counterpath differs")


def _validate_opaque_and_ciphertexts(by_id: dict[str, Json]) -> None:
    base_fields = _fields(by_id["zip229-all-pools"])
    for stem, field in _OPAQUE_FIELDS.items():
        for role in ("txid", "auth"):
            identifier = f"zip229-{stem}-{role}"
            _require(_deltas(base_fields, _fields(by_id[identifier])) == {field},
                     f"{identifier}: not the independently selected opaque field change")
    for identifier in _REQUIRED_GROUPS["ciphertexts"]:
        pool, offset = identifier.removeprefix("zip229-").split("-ciphertext-")
        fields = _fields(by_id[identifier])
        extent = (("sapling_outputs", 0, "encrypted_ciphertext") if pool == "sapling" else
                  (pool, "actions", 0, "encrypted_ciphertext"))
        _require(_deltas(base_fields, fields) == {extent}, f"{identifier}: wrong ciphertext source field")
        original, changed = base_fields, fields
        for key in extent:
            original, changed = original[key], changed[key]
        _require([i for i, (a, b) in enumerate(zip(original, changed, strict=True)) if a != b] == [int(offset)],
                 f"{identifier}: wrong ciphertext boundary byte")


def _validate_raw_fields(by_id: dict[str, Json]) -> None:
    disabled = _transaction(by_id["zip229-flags-disabled"])
    _require(disabled.orchard.flags == b"\0" and disabled.ironwood.flags == b"\0",
             "disabled action flags were normalized or dropped")
    bit2 = _transaction(by_id["zip229-flags-bit2"])
    _require(bit2.orchard.flags == b"\x04" and bit2.ironwood.flags == b"\x04", "bit 2 was not raw-preserved")
    high = _transaction(by_id["zip229-flags-high-bit"])
    _require(high.orchard.flags == b"\x83" and high.ironwood.flags == b"\x87", "high flag bits were normalized")
    extrema = _transaction(by_id["zip229-balance-extrema"])
    _require(int.from_bytes(extrema.sapling_value_balance or b"", "little", signed=True) == reference.MIN_I64
             and int.from_bytes(extrema.orchard.value_balance or b"", "little", signed=True) == reference.MAX_I64
             and int.from_bytes(extrema.ironwood.value_balance or b"", "little", signed=True) == reference.MIN_I64,
             "signed raw balance extrema differ")


def _validate_raw_proof_lengths(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    for label, length in (("zero", 0), ("short", 1), ("long", 253)):
        txid, auth = (f"zip229-raw-proof-{label}-{operation}" for operation in ("txid", "auth"))
        transaction = _transaction(by_id[txid])
        _require(transaction.orchard.proof is not None and len(transaction.orchard.proof) == length,
                 f"{label}: raw Orchard proof length was not retained")
        _require(isinstance(answers[txid], dict) and isinstance(answers[auth], dict),
                 f"{label}: raw proof length case refused")
        _strict_equal(native_eligibility(_request(by_id[txid])), {
            "applicable": False, "basis": "orchard-proof-length", "nativeExclusion": "proof-length",
        }, f"{label}: raw proof native exclusion")


def _validate_reader_boundaries(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    reader_ids = _REQUIRED_GROUPS["typed-reader-boundaries"]
    _require(set(REQUIRED_READER_POSITIVES) | set(REQUIRED_READER_REFUSALS) == set(reader_ids),
             "typed reader mandatory IDs differ from the reviewed boundary group")
    _require(not set(REQUIRED_READER_POSITIVES) & set(REQUIRED_READER_REFUSALS),
             "typed reader positive and refusal IDs overlap")

    expected_amounts = {
        "negative": -1,
        "zero": 0,
        "max-money": MAX_MONEY,
        "over-max-money": MAX_MONEY + 1,
        "i64-max": reference.MAX_I64,
    }
    for label, value in expected_amounts.items():
        identifier = f"zip229-reader-output-{label}"
        tx = _transaction(by_id[identifier])
        _require(_shape(tx) == (0, 1, 0, 0, 0, 0)
                 and int.from_bytes(tx.outputs[0].value, "little", signed=True) == value,
                 f"{identifier}: transparent output boundary source differs")
        _require(isinstance(answers[identifier], dict), f"{identifier}: raw digest unexpectedly refused")

    expected_coinbase_scripts = {
        "valid-min": b"\x51\0",
        "valid-max": b"\x51" + b"\0" * 99,
        "empty": b"",
        "one-byte": b"\x51",
        "overlong": b"\x51" + b"\0" * 100,
        "noncanonical-0101": b"\x01\x01",
    }
    for label, script in expected_coinbase_scripts.items():
        identifier = f"zip229-reader-coinbase-{label}"
        tx = _transaction(by_id[identifier])
        _require(_shape(tx) == (1, 0, 0, 0, 0, 0)
                 and tx.inputs[0].outpoint == _FULL_NULL_OUTPOINT
                 and tx.inputs[0].script_sig_field == bytes((len(script),)) + script,
                 f"{identifier}: full-null coinbase source differs")
        _require(isinstance(answers[identifier], dict), f"{identifier}: raw digest unexpectedly refused")
    mixed_id = "zip229-reader-mixed-null-short"
    mixed = _transaction(by_id[mixed_id])
    _require(_shape(mixed) == (2, 0, 0, 0, 0, 0) and mixed.inputs[0].outpoint != _FULL_NULL_OUTPOINT
             and mixed.inputs[1].outpoint == _FULL_NULL_OUTPOINT and mixed.inputs[1].script_sig_field == b"\x01\x51"
             and reference.classification(mixed) == "ordinary" and isinstance(answers[mixed_id], dict),
             f"{mixed_id}: full-null input of a non-coinbase transaction differs")
    nonnull_id = "zip229-reader-zero-hash-nonnull-outpoint"
    nonnull = _transaction(by_id[nonnull_id])
    _require(_shape(nonnull) == (1, 0, 0, 0, 0, 0) and nonnull.inputs[0].outpoint[:32] == bytes(32)
             and nonnull.inputs[0].outpoint != _FULL_NULL_OUTPOINT and nonnull.inputs[0].script_sig_field == b"\x01\x51"
             and reference.classification(nonnull) == "ordinary" and isinstance(answers[nonnull_id], dict),
             f"{nonnull_id}: half-null transparent input differs")

    for identifier in REQUIRED_READER_POSITIVES:
        _strict_equal(native_eligibility(_request(by_id[identifier])), {
            "applicable": True, "basis": "known-v6-typed-digest-domain", "nativeExclusion": None,
        }, f"{identifier}: typed reader positive eligibility")
    for identifier, (basis, native_exclusion) in REQUIRED_READER_REFUSALS.items():
        _strict_equal(native_eligibility(_request(by_id[identifier])), {
            "applicable": False, "basis": basis, "nativeExclusion": native_exclusion,
        }, f"{identifier}: typed reader refusal eligibility")

    h424 = by_id["zip229-h424-overmoney-transparent-prefix"]
    request = _request(h424)
    source = bytes.fromhex(request["sourceHex"])
    tx = _transaction(h424)
    _require(_h424_typed_transparent_prefix(source, request["start"], request["limit"], tx)
             and _transparent_output_exclusion(tx) == ("transparent-output-above-max-money", "money-range")
             and not _h424_typed_splice(source, request["start"], request["limit"], tx),
             "H424 transparent-prefix over-money guard was bypassed")



def _validate_modes(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    expected = {"all": 1, "none": 2, "single": 3, "acp-all": 0x81, "acp-none": 0x82, "acp-single": 0x83}
    previous = [{"value": 41, "scriptPubKey": "51"}, {"value": 10_000_044, "scriptPubKey": "a914" + "22" * 20 + "87"}]
    for label, tag in expected.items():
        identifier = f"zip229-mode-{label}"
        row, request, answer = by_id[identifier], _request(by_id[identifier]), answers[identifier]
        _require(isinstance(answer, dict), f"mode {label}: refused")
        _strict_equal(request["signing"], {"target": "transparent", "inputIndex": 1, "hashType": tag,
                                            "previousOutputs": previous}, f"mode {label}: signing context")
        _strict_equal(row.get("metadata"), {"hashType": tag, "multiInputOutput": True, "multiPool": True,
                                             "typedSuffix": _H424_TYPED_SUFFIX}, f"mode {label}: source provenance")
        _strict_equal(native_eligibility(request), {
            "applicable": True, "basis": "h424-authenticated-multipool-suffix", "nativeExclusion": None,
        }, f"mode {label}: native eligibility")
        transparent = answer["tree"]["children"][1]
        _require(transparent["stage"] == "v5TransparentSignature" and bytes.fromhex(transparent["input"])[0] == tag,
                 f"mode {label}: hash type input differs")
        children = transparent["children"]
        acp = bool(tag & 0x80)
        _require(all(_input(children[index], children[index]["stage"]) == b"" for index in range(4)) == acp,
                 f"mode {label}: prevout/amount/script/sequence ACP behavior differs")
        output = _input(children[4], "v5Outputs")
        _require(bool(output) == (tag & 0x1f in (1, 3)), f"mode {label}: output mode behavior differs")

    def transparent_messages(label: str) -> tuple[bytes, ...]:
        answer = answers[f"zip229-mode-{label}"]
        assert isinstance(answer, dict)
        transparent = answer["tree"]["children"][1]
        return tuple(_input(child, child["stage"]) for child in transparent["children"])

    all_mode, none_mode = transparent_messages("all"), transparent_messages("none")
    single_mode, acp_all_mode = transparent_messages("single"), transparent_messages("acp-all")
    _require(all_mode[4] and not none_mode[4], "mode NONE did not independently omit outputs")
    _require(all_mode[4] != single_mode[4] and single_mode[4], "mode SINGLE did not independently select one output")
    _require(all(all_mode[index] for index in range(4)) and not any(acp_all_mode[index] for index in range(4)),
             "ANYONECANPAY did not independently omit prevout, amount, script, and sequence")
    for label, (base, fields, context, _) in _MODE_FIELDS.items():
        left, right = (by_id[f"zip229-mode-{key}"] for key in (base, label))
        _require(_deltas(_fields(left), _fields(right)) == fields and
                 _deltas(_request(left)["signing"], _request(right)["signing"]) == context and
                 native_eligibility(_request(right))["applicable"],
                 f"mode {label}: altered ignored/committed material differs from reviewed source")


def _validate_context(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    expected = {
        "zip229-coinbase-transparent-refused": ("context", "transparent-target"),
        "zip229-context-negative-hash": ("context", "hash-type-width"),
        "zip229-context-wide-hash": ("context", "hash-type-width"),
        "zip229-context-undefined-04": ("context", "undefined-hash-type"),
        "zip229-context-index": ("context", "input-index"),
        "zip229-context-single-missing": ("context", "single-missing-output"),
        "zip229-context-acp-single-missing": ("context", "single-missing-output"),
        "zip229-context-previous-short": ("context", "previous-output-count"),
        "zip229-context-previous-long": ("context", "previous-output-count"),
        "zip229-context-value-low": ("context", "previous-output-value"),
        "zip229-context-value-high": ("context", "previous-output-value"),
        "zip229-context-target": ("context", "target"),
    }
    for identifier, refusal in expected.items():
        _strict_equal(answers[identifier], refusal, f"{identifier}: intended guard")
    selected = _request(by_id["zip229-signed-previous-min"])
    for label, value in (("min", reference.MIN_I64), ("negative", -37), ("zero", 0), ("max", reference.MAX_I64)):
        answer = answers[f"zip229-signed-previous-{label}"]
        _require(isinstance(answer, dict), f"signed previous {label}: refused")
        selected_input = _input(answer["tree"], "v5SelectedInput")
        _require(selected_input[36:44] == value.to_bytes(8, "little", signed=True),
                 f"signed previous {label}: selected message bytes differ")
    _require(selected["signing"]["inputIndex"] == 1, "signed value positive neighbor lost selected input")


def _validate_relation_groups(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    for relation in _RELATION_GROUPS:
        identifier, left_id, right_id = relation["id"], relation["left"], relation["right"]
        _require(_request(by_id[left_id])["operation"] == relation["operation"]
                 and _request(by_id[right_id])["operation"] == relation["operation"],
                 f"{identifier}: pair operation binding differs")
        left, right = answers[left_id], answers[right_id]
        _require(isinstance(left, dict) and isinstance(right, dict), f"{identifier}: pair member refused")
        same = left["digest"] == right["digest"]
        _require(same == (relation["expectDigest"] == "same"),
                 f"{identifier}: observed digest relation differs")


def _validate_branch(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    raw = answers["zip229-unknown-branch-raw"]
    _require(isinstance(raw, dict), "unknown branch must remain raw-digest representable")
    disposition = native_eligibility(_request(by_id["zip229-unknown-branch-raw"]))
    _strict_equal(disposition, {"applicable": False, "basis": "unknown-consensus-branch", "nativeExclusion": "branch"},
                  "unknown branch native exclusion")
def _validate_reviewed_synthetic(by_id: dict[str, Json], answers: dict[str, Json | tuple[str, str]]) -> None:
    for identifier, digest in _REVIEWED_SYNTHETIC_DIGESTS.items():
        answer = answers[identifier]
        _require(isinstance(answer, dict) and answer["digest"] == digest,
                 f"{identifier}: fixed synthetic digest differs")
        _strict_equal(by_id[identifier].get("reviewedDigest"), {
            "digest": digest,
            "kind": "reviewed-fixed-synthetic",
            "origin": "source-authored bounded V6 bytes; Python hashlib BLAKE2b calculation",
            "notUpstream": True,
            "notLeanOrNative": True,
        }, f"{identifier}.reviewedDigest")




def validate(rows: list[Json]) -> Json:
    """Fail closed for the independently specified ordinary-gate fixture set."""
    _require(isinstance(rows, list), "candidate cases are not a list")
    identifiers = tuple(row.get("id") if isinstance(row, dict) else None for row in rows)
    if identifiers != _REQUIRED_IDS:
        missing = [identifier for identifier in _REQUIRED_IDS if identifier not in identifiers]
        if missing:
            raise InventoryError("missing required ZIP229 cells: " + ", ".join(missing))
        unexpected = [repr(identifier) for identifier in identifiers if identifier not in _REQUIRED_IDS]
        if unexpected:
            raise InventoryError("unexpected ZIP229 cells: " + ", ".join(unexpected))
        raise InventoryError("ZIP229 required cell order differs")
    _require(len(set(identifiers)) == len(identifiers), "ZIP229 case IDs are duplicated")
    by_id = {row["id"]: row for row in rows}
    answers: dict[str, Json | tuple[str, str]] = {}
    for identifier in _REQUIRED_IDS:
        row = by_id[identifier]
        _require(isinstance(row.get("family"), str) and isinstance(row.get("provenance"), dict),
                 f"{identifier}: fixture metadata differs")
        if identifier == "zip229-v5-anchor-counterpath":
            _request(row)
            continue
        answers[identifier] = _answer(row)
    _validate_upstream(by_id, answers)
    _validate_presence(by_id, answers)
    _validate_interval_occurrence(by_id, answers)
    _validate_anchors(by_id, answers)
    _validate_opaque_and_ciphertexts(by_id)
    _validate_raw_fields(by_id)
    _validate_raw_proof_lengths(by_id, answers)
    _validate_reader_boundaries(by_id, answers)
    _validate_modes(by_id, answers)
    _validate_context(by_id, answers)
    _validate_relation_groups(by_id, answers)
    _validate_branch(by_id, answers)
    _validate_reviewed_synthetic(by_id, answers)
    native = {identifier: native_eligibility(_request(row)) for identifier, row in by_id.items()
              if identifier != "zip229-v5-anchor-counterpath"}
    applicable = sorted(identifier for identifier, disposition in native.items() if disposition["applicable"])
    excluded = sorted(identifier for identifier, disposition in native.items() if not disposition["applicable"])
    _require("zip229-upstream-nu7-empty-txid" in applicable,
             "actual upstream typed V6 literal was incorrectly excluded from native eligibility")
    return {"schemaVersion": 1, "inventory": "zip229-independent-source-bound-v1",
            "requiredCases": list(_REQUIRED_IDS), "requiredGroups": {key: list(value) for key, value in _REQUIRED_GROUPS.items()},
            "relationGroups": relation_groups(), "sourceCells": len(_REQUIRED_IDS), "nativeEligibility": native,
            "nativeApplicable": applicable, "nativeExcluded": excluded}


def validate_cases(rows: list[Json]) -> Json:
    """Explicit ordinary-gate entry point; an alias kept for command dispatch."""
    return validate(rows)
