"""Fixed semantic obligations for reviewed authored V5 source anchors.

This module deliberately describes why each authored source qualifies without using
its generator's expected projection, provenance, or native declaration.  It shares
the bounded ZIP 244 parser with the independent reference, but fixes the required
bundle shapes, scalar values, opaque-tail widths, framing relations, and original
corpus pins here.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from functools import lru_cache
import hashlib
from pathlib import Path
from typing import Any

import zip244_reference as reference

Json = dict[str, Any]


class SourceObligationError(ValueError):
    """A generator-supplied authored source missed its fixed semantic obligation."""


@dataclass(frozen=True)
class QualifiedAnchor:
    """The independently parsed source interval accepted for one anchor."""

    key: str
    raw: bytes
    start: int
    limit: int
    stop: int
    classification: str


@dataclass(frozen=True)
class _Shape:
    counts: tuple[int, int, int, int, int]
    branch: int
    lock_time: int
    expiry_height: int
    sapling_balance: int | None
    orchard_flags: int | None
    orchard_balance: int | None
    orchard_proof_bytes: int | None


_V5_BRANCH = 0xC2D6D0B4
_NU62_BRANCH = 0x5437F330
_NU63_BRANCH = 0x37A5165B
_PROOF_TWO_ACTIONS = 2720 + 2272 * 2

# ``counts`` order is transparent inputs, transparent outputs, Sapling spends,
# Sapling outputs, Orchard actions.  The parser checks the V5 envelope; the tail
# checker below separately fixes the exact fields that presence requires.
_SHAPES: dict[str, _Shape] = {
    "v5-original-mainnet-sapling": _Shape((0, 0, 1, 2, 0), _V5_BRANCH, 0, 1_687_153, 1_000, None, None, None),
    "v5-original-testnet-spend-orchard": _Shape((0, 0, 4, 0, 2), _V5_BRANCH, 0, 1_842_461, 1_000_000_000, 3, -1_000_000_000, _PROOF_TWO_ACTIONS),
    "v5-original-testnet-all-bundles": _Shape((1, 0, 0, 1, 2), _V5_BRANCH, 0, 1_842_506, -249_999_000, 3, 0, _PROOF_TWO_ACTIONS),
    "v5-presence-all-absent": _Shape((0, 0, 0, 0, 0), _V5_BRANCH, 0x10203040, 0xA1B2C3D4, None, None, None, None),
    "v5-presence-transparent-only": _Shape((1, 1, 0, 0, 0), _V5_BRANCH, 0x01020304, 0xA1B2C3D4, None, None, None, None),
    "v5-presence-sapling-spend-only": _Shape((0, 0, 1, 0, 0), _V5_BRANCH, 0x11223344, 0x55667788, -37, None, None, None),
    "v5-presence-sapling-output-only-zero-balance": _Shape((0, 0, 0, 1, 0), _V5_BRANCH, 0x99AABBCC, 0x01010101, 0, None, None, None),
    "v5-presence-sapling-both": _Shape((0, 0, 1, 1, 0), _V5_BRANCH, 0x22334455, 0x66778899, 1, None, None, None),
    "v5-presence-orchard-only": _Shape((0, 0, 0, 0, 2), _V5_BRANCH, 0xDEADBEEF, 0xCAFEBABE, None, 3, -1, _PROOF_TWO_ACTIONS),
    "v5-presence-all-pools": _Shape((2, 1, 2, 2, 2), _V5_BRANCH, 0x0A0B0C0D, 0x0E0F1011, -37, 3, 73, _PROOF_TWO_ACTIONS),
    "v5-asymmetric-multi": _Shape((2, 1, 2, 2, 2), _V5_BRANCH, 0x0A0B0C0D, 0x0E0F1011, -37, 3, 73, _PROOF_TWO_ACTIONS),
    "v5-sapling-proof-order-swap": _Shape((2, 1, 2, 2, 2), _V5_BRANCH, 0x0A0B0C0D, 0x0E0F1011, -37, 3, 73, _PROOF_TWO_ACTIONS),
    "v5-orchard-signature-order-swap": _Shape((2, 1, 2, 2, 2), _V5_BRANCH, 0x0A0B0C0D, 0x0E0F1011, -37, 3, 73, _PROOF_TWO_ACTIONS),
    "v5-orchard-proof-below-zero": _Shape((0, 0, 0, 0, 2), _V5_BRANCH, 0x13579BDF, 0x2468ACE0, None, 3, 0, 0),
    "v5-orchard-proof-nu62-zero": _Shape((0, 0, 0, 0, 2), _NU62_BRANCH, 0x13579BDF, 0x2468ACE0, None, 3, 0, 0),
    "v5-orchard-proof-at-canonical": _Shape((0, 0, 0, 0, 2), _V5_BRANCH, 0x13579BDF, 0x2468ACE0, None, 3, 0, _PROOF_TWO_ACTIONS),
    "v5-orchard-proof-above": _Shape((0, 0, 0, 0, 2), _V5_BRANCH, 0x13579BDF, 0x2468ACE0, None, 3, 0, _PROOF_TWO_ACTIONS + 1),
    "v5-scalars-unknown-branch": _Shape((0, 0, 0, 0, 0), 0xA5A5A5A5, 0, 0xFFFFFFFF, None, None, None, None),
    "v5-scalars-reserved-orchard-flags": _Shape((0, 0, 0, 0, 1), _V5_BRANCH, 0, 1, None, 0x83, (1 << 63) - 1, 1),
    "v5-scalars-sapling-int64-min": _Shape((0, 0, 1, 0, 0), _V5_BRANCH, 0xFFFFFFFF, 0, -(1 << 63), None, None, None),
    "v5-scalars-orchard-int64-max": _Shape((0, 0, 0, 0, 1), _V5_BRANCH, 0, 0xFFFFFFFF, None, 3, (1 << 63) - 1, 1),
    "v5-orchard-reserved-bit2-nu63": _Shape((0, 0, 0, 0, 2), _NU63_BRANCH, 0, 1, None, 7, 0, _PROOF_TWO_ACTIONS),
    "v5-orchard-disabled-spends-retain-actions": _Shape((0, 0, 0, 0, 2), _V5_BRANCH, 0, 1, None, 2, 0, _PROOF_TWO_ACTIONS),
    "v5-nonzero-start-bounded-prefix": _Shape((2, 1, 2, 2, 2), _V5_BRANCH, 0x0A0B0C0D, 0x0E0F1011, -37, 3, 73, _PROOF_TWO_ACTIONS),
    "v5-same-source-replaced-surroundings": _Shape((2, 1, 2, 2, 2), _V5_BRANCH, 0x0A0B0C0D, 0x0E0F1011, -37, 3, 73, _PROOF_TWO_ACTIONS),
    "v5-prefix-preserves-selected-trailing": _Shape((2, 1, 2, 2, 2), _V5_BRANCH, 0x0A0B0C0D, 0x0E0F1011, -37, 3, 73, _PROOF_TWO_ACTIONS),
}

RAW_KEYS = (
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
TYPED_NATIVE_KEYS = (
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
_REQUIRED_KEYS = tuple(dict.fromkeys((*RAW_KEYS, *TYPED_NATIVE_KEYS)))
_CLASSIFICATION = {
    **{key: "exact" for key in _REQUIRED_KEYS},
    "v5-nonzero-start-bounded-prefix": "prefix",
    "v5-same-source-replaced-surroundings": "prefix",
    "v5-prefix-preserves-selected-trailing": "trailing",
}

# These pins are deliberately only for the original public corpus.  Synthetic
# anchors below are qualified by their decoded semantics and cross-anchor
# relations rather than by whole-byte fingerprints.
_ORIGINALS = {
    "v5-original-mainnet-sapling": {
        "path": "vendor/zebra/zebra-test/src/vectors/block-main-1-687-113.txt",
        "textSha256": "0003fe3e22ed3adc390b36df6c0ef76e42f78b7c4075a67b7f9f1cfb5c60d444",
        "rawSha256": "04fc64dfeea5f8f321018b74dbf63d59a6b97416752b7c57391e20a208d88229",
        "bytes": 11730, "interval": (6976, 9353),
        "transactionSha256": "1f117e7c325c2b69ba5347be51b1a8062811c8463a00411ff16e6889711b1150",
    },
    "v5-original-testnet-spend-orchard": {
        "path": "vendor/zebra/zebra-test/src/vectors/block-test-1-842-421.txt",
        "textSha256": "b17a74ab48373f511dec578ff474bfaf227c7b55a9afe91ad9c40595e7fb5ea4",
        "rawSha256": "d0a3527c87773aaaa061320e5eb9ced29966cd1649e0eb0dce0b5365c41c70d1",
        "bytes": 12367, "interval": (1690, 12367),
        "transactionSha256": "96f9312032f60936fc56b3ac07d03108f3d432b9af506688ab8968397f1c21d1",
    },
    "v5-original-testnet-all-bundles": {
        "path": "vendor/zebra/zebra-test/src/vectors/block-test-1-842-468.txt",
        "textSha256": "06a91ceaabc818a3a3192a8fe5d93dee1ac28e4ce731d48cd2a9516341a2bdac",
        "rawSha256": "78544791980941e172d0dd807b21f8fbe3c763ecd85bfa9d47d21a363400693e",
        "bytes": 12022, "interval": (1690, 12022),
        "transactionSha256": "9b8bc9dd7397d18b056a2800da167c2ab2018a42b9cfbdd2695e87e3ddc7df63",
    },
}

_NATIVE_DECLARATIONS = {
    "v5-original-mainnet-sapling": ("success", "Pinned original Zebra block transaction; native observer receives only original transaction bytes.", None),
    "v5-original-testnet-spend-orchard": ("success", "Pinned original Zebra block transaction; native observer receives only original transaction bytes.", None),
    "v5-original-testnet-all-bundles": ("success", "Pinned original Zebra block transaction; native observer receives only original transaction bytes.", None),
    "v5-presence-all-absent": ("success", "Pinned Zebra V5 vector test documents empty V5 deserialization; no admission claim.", None),
    "v5-presence-transparent-only": ("success", "Only original transparent records and a known embedded branch are used.", None),
    "v5-presence-sapling-spend-only": ("success", "All typed Sapling fields are original reader-observed records.", None),
    "v5-presence-sapling-output-only-zero-balance": ("success", "The present zero balance is serialized despite no Sapling spends.", None),
    "v5-presence-sapling-both": ("success", "All typed Sapling fields are original reader-observed records.", None),
    "v5-presence-orchard-only": ("success", "All Orchard action and tail encodings are original reader-observed records.", None),
    "v5-presence-all-pools": ("success", "All fixed typed records are sampled from pinned accepted-vector transactions.", None),
    "v5-asymmetric-multi": ("success", "Every typed component is an original record; cardinalities are intentionally asymmetric.", None),
    "v5-orchard-proof-below-zero": ("success", "Locked pre-NU6.2 Orchard allows the actual declared length.", None),
    "v5-orchard-proof-nu62-zero": ("refused", "The embedded NU6.2 branch selects Orchard V2 size enforcement.", "zcash_primitives 0.31.0 transaction/components/orchard.rs:139-152,169-179"),
    "v5-orchard-proof-at-canonical": ("success", "Locked pre-NU6.2 Orchard allows the actual declared length.", None),
    "v5-orchard-proof-above": ("success", "Locked pre-NU6.2 Orchard allows the actual declared length.", None),
    "v5-scalars-unknown-branch": ("refused", "The original branch word is not a BranchId enum member.", "zcash_primitives 0.31.0 transaction/mod.rs:1152-1166"),
    "v5-scalars-reserved-orchard-flags": ("refused", "Flags::from_byte rejects reserved bits in V5's Orchard pool.", "zcash_primitives 0.31.0 transaction/components/orchard.rs:187-202,310-315"),
    "v5-scalars-sapling-int64-min": ("refused", "The signed source balance exceeds the SDK money domain.", "zcash_primitives 0.31.0 transaction/components/sapling.rs:450-472 and transaction/mod.rs:1082-1087"),
    "v5-scalars-orchard-int64-max": ("refused", "The signed source balance exceeds the SDK money domain.", "zcash_primitives 0.31.0 transaction/components/orchard.rs:121-123 and transaction/mod.rs:1082-1087"),
    "v5-orchard-reserved-bit2-nu63": ("refused", "The V5 Orchard pool still reserves bit 2.", "zcash_primitives 0.31.0 transaction/components/orchard.rs:187-202,310-315"),
    "v5-nonzero-start-bounded-prefix": ("success", "The bounded interval in the original backing contains one complete transaction.", None),
}


def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise SourceObligationError(detail)


def _integer(wire: bytes | None, *, signed: bool = False) -> int | None:
    return None if wire is None else int.from_bytes(wire, "little", signed=signed)


def _source(case: Json, key: str) -> tuple[bytes, int, int]:
    raw = case.get("raw")
    supplied = case.get("input")
    _require(isinstance(raw, bytes), f"{key}: generator source is not bytes")
    _require(isinstance(supplied, dict), f"{key}: generator source interval is absent")
    source_hex, start, limit = supplied.get("sourceHex"), supplied.get("start"), supplied.get("limit")
    _require(isinstance(source_hex, str), f"{key}: generator source hex is absent")
    _require(type(start) is int and type(limit) is int, f"{key}: generator interval is not exact integers")
    try:
        encoded = bytes.fromhex(source_hex)
    except ValueError as error:
        raise SourceObligationError(f"{key}: generator source hex is invalid") from error
    _require(encoded == raw, f"{key}: raw bytes and source interval backing differ")
    _require(0 <= start <= limit <= len(raw), f"{key}: generator source interval is outside its backing")
    return raw, start, limit


def _check_tails(key: str, tx: reference.V5Transaction, shape: _Shape) -> None:
    inputs, outputs, spends, sapling_outputs, actions = shape.counts
    del inputs, outputs
    if spends or sapling_outputs:
        _require(_integer(tx.sapling_value_balance, signed=True) == shape.sapling_balance,
                 f"{key}: decoded Sapling value balance differs")
        _require(tx.sapling_binding_sig is not None and len(tx.sapling_binding_sig) == 64,
                 f"{key}: Sapling binding authorization tail differs")
        if spends:
            _require(tx.sapling_anchor is not None and len(tx.sapling_anchor) == 32,
                     f"{key}: Sapling shared anchor tail differs")
        else:
            _require(tx.sapling_anchor is None, f"{key}: output-only Sapling source has an anchor")
        _require(all(len(item.proof) == 192 and len(item.spend_auth_sig) == 64 for item in tx.sapling_spends),
                 f"{key}: Sapling spend proof or authorization tail width differs")
        _require(all(len(item.proof) == 192 for item in tx.sapling_outputs),
                 f"{key}: Sapling output proof tail width differs")
    else:
        _require(tx.sapling_value_balance is None and tx.sapling_anchor is None and tx.sapling_binding_sig is None,
                 f"{key}: absent Sapling bundle retained a tail")

    if actions:
        _require(_integer(tx.orchard_flags) == shape.orchard_flags,
                 f"{key}: decoded Orchard flags differ")
        _require(_integer(tx.orchard_value_balance, signed=True) == shape.orchard_balance,
                 f"{key}: decoded Orchard value balance differs")
        _require(tx.orchard_anchor is not None and len(tx.orchard_anchor) == 32,
                 f"{key}: Orchard anchor tail differs")
        _require(tx.orchard_proof is not None and len(tx.orchard_proof) == shape.orchard_proof_bytes,
                 f"{key}: Orchard opaque proof length differs")
        _require(all(len(item.spend_auth_sig) == 64 for item in tx.orchard_actions),
                 f"{key}: Orchard action authorization tail width differs")
        _require(tx.orchard_binding_sig is not None and len(tx.orchard_binding_sig) == 64,
                 f"{key}: Orchard binding authorization tail differs")
    else:
        _require(all(value is None for value in (tx.orchard_flags, tx.orchard_value_balance, tx.orchard_anchor,
                                                  tx.orchard_proof, tx.orchard_binding_sig)),
                 f"{key}: absent Orchard bundle retained a tail")


def _check_shape(key: str, tx: reference.V5Transaction) -> None:
    shape = _SHAPES[key]
    counts = (len(tx.inputs), len(tx.outputs), len(tx.sapling_spends), len(tx.sapling_outputs), len(tx.orchard_actions))
    _require(counts == shape.counts, f"{key}: decoded pool presence/counts differ")
    _require(_integer(tx.branch) == shape.branch, f"{key}: decoded consensus branch differs")
    _require(_integer(tx.lock_time) == shape.lock_time, f"{key}: decoded lock time differs")
    _require(_integer(tx.expiry_height) == shape.expiry_height, f"{key}: decoded expiry height differs")
    _check_tails(key, tx, shape)


def _check_original(root: Path, key: str, raw: bytes, start: int, limit: int) -> None:
    pin = _ORIGINALS[key]
    text = (root / pin["path"]).read_text(encoding="utf-8")
    corpus = bytes.fromhex(text.strip())
    _require(hashlib.sha256(text.encode()).hexdigest() == pin["textSha256"], f"{key}: pinned corpus text hash differs")
    _require(len(corpus) == pin["bytes"] and hashlib.sha256(corpus).hexdigest() == pin["rawSha256"],
             f"{key}: pinned corpus bytes hash differs")
    _require(raw == corpus, f"{key}: source no longer names the pinned original corpus")
    _require((start, limit) == pin["interval"], f"{key}: pinned original corpus interval differs")
    _require(hashlib.sha256(raw[start:limit]).hexdigest() == pin["transactionSha256"],
             f"{key}: pinned original corpus transaction hash differs")


def _check_relations(anchors: dict[str, QualifiedAnchor], views: dict[str, reference.V5Transaction]) -> None:
    base = views["v5-asymmetric-multi"]
    proof_swap = views["v5-sapling-proof-order-swap"]
    expected_proof_swap = replace(base, sapling_spends=(
        replace(base.sapling_spends[0], proof=base.sapling_spends[1].proof),
        replace(base.sapling_spends[1], proof=base.sapling_spends[0].proof),
    ))
    _require(base.sapling_spends[0].proof != base.sapling_spends[1].proof,
             "v5-sapling-proof-order-swap: selected Sapling proof ordinals are not asymmetric")
    _require(proof_swap == expected_proof_swap,
             "v5-sapling-proof-order-swap: selected Sapling proof ordinal swap differs")

    signature_swap = views["v5-orchard-signature-order-swap"]
    expected_signature_swap = replace(base, orchard_actions=(
        replace(base.orchard_actions[0], spend_auth_sig=base.orchard_actions[1].spend_auth_sig),
        replace(base.orchard_actions[1], spend_auth_sig=base.orchard_actions[0].spend_auth_sig),
    ))
    _require(base.orchard_actions[0].spend_auth_sig != base.orchard_actions[1].spend_auth_sig,
             "v5-orchard-signature-order-swap: selected Orchard authorization ordinals are not asymmetric")
    _require(signature_swap == expected_signature_swap,
             "v5-orchard-signature-order-swap: selected Orchard authorization ordinal swap differs")

    below = views["v5-orchard-proof-below-zero"]
    nu62 = views["v5-orchard-proof-nu62-zero"]
    _require(nu62 == replace(below, branch=nu62.branch),
             "v5-orchard-proof-nu62-zero: branch distinction changed more than the selected branch word")
    at = views["v5-orchard-proof-at-canonical"]
    above = views["v5-orchard-proof-above"]
    _require(above.orchard_proof == at.orchard_proof + b"\xa5",
             "v5-orchard-proof-above: opaque proof boundary is not exactly canonical plus one byte")

    base_anchor = anchors["v5-asymmetric-multi"]
    selected = base_anchor.raw[base_anchor.start:base_anchor.stop]
    nonzero = anchors["v5-nonzero-start-bounded-prefix"]
    replaced = anchors["v5-same-source-replaced-surroundings"]
    trailing = anchors["v5-prefix-preserves-selected-trailing"]
    _require(nonzero.start == 7 and nonzero.raw[:nonzero.start] == b"\x91\x92\x93\x94\x95\x96\x97"
             and nonzero.raw[nonzero.limit:] == b"\xe1\xe2\xe3\xe4\xe5"
             and nonzero.raw[nonzero.start:nonzero.stop] == selected,
             "v5-nonzero-start-bounded-prefix: bounded source/surrounding relation differs")
    _require(replaced.start == 7 and replaced.raw[:replaced.start] == b"\x7e" * 7
             and replaced.raw[replaced.limit:] == b"\x89" * 8
             and replaced.raw[replaced.start:replaced.stop] == selected,
             "v5-same-source-replaced-surroundings: bounded source/surrounding relation differs")
    _require(trailing.start == 0 and trailing.raw[:trailing.stop] == selected
             and trailing.raw[trailing.stop:trailing.limit] == b"\x7a\x7b\x7c",
             "v5-prefix-preserves-selected-trailing: selected prefix/trailing relation differs")


def _signature(sources: dict[str, Json]) -> tuple[tuple[str, bytes, int, int], ...]:
    missing = set(_REQUIRED_KEYS) - set(sources)
    _require(not missing, f"reviewed authored V5 anchors are missing {sorted(missing)}")
    return tuple((key, *_source(sources[key], key)) for key in _REQUIRED_KEYS)


@lru_cache(maxsize=4)
def _validate_cached(root: Path, signature: tuple[tuple[str, bytes, int, int], ...]) -> tuple[tuple[str, QualifiedAnchor], ...]:
    anchors: dict[str, QualifiedAnchor] = {}
    views: dict[str, reference.V5Transaction] = {}
    for key, raw, start, limit in signature:
        if key in _ORIGINALS:
            _check_original(root, key, raw, start, limit)
        try:
            tx = reference.parse(raw, start, limit)
        except reference.ReferenceError as error:
            raise SourceObligationError(f"{key}: independently parsed source is invalid: {error.kind}/{error.code}") from error
        _check_shape(key, tx)
        classification = _CLASSIFICATION[key]
        if classification == "trailing":
            _require(tx.stop < limit, f"{key}: required selected trailing bytes are absent")
        else:
            _require(tx.stop == limit, f"{key}: bounded source did not end at its selected interval")
        anchors[key] = QualifiedAnchor(key, raw, start, limit, tx.stop, classification)
        views[key] = tx
    _check_relations(anchors, views)
    return tuple(anchors.items())


def validate_anchors(root: Path, sources: dict[str, Json]) -> dict[str, QualifiedAnchor]:
    """Independently qualify every raw and native reviewed source before use."""
    return dict(_validate_cached(root.resolve(), _signature(sources)))


def clear_cache() -> None:
    """Clear only memoized decoded anchors for fresh generator-substitution controls."""
    _validate_cached.cache_clear()


def native_declarations() -> dict[str, Json]:
    """Return fixed typed-reader eligibility declarations, never generator labels."""
    declarations: dict[str, Json] = {}
    for key in TYPED_NATIVE_KEYS:
        expectation, predicate, source = _NATIVE_DECLARATIONS[key]
        declaration = {"expectation": expectation, "predicate": predicate, "source": source}
        if expectation == "refused":
            declaration["kind"] = "typed-reader"
        declarations[f"zip244-native-domain-{key}"] = declaration
    return declarations
