"""Source-authored raw request fixtures for the ZIP 229 digest qualification gate.

The rows are not native claims and their semantic inventory is intentionally
separate in :mod:`zip229_inventory`.  Expectations are calculated only by the
independent ``hashlib`` reference; no Lean, Zebra, or staged digest reply is an
input to fixture construction.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from typing import Any

import zip229_reference as reference

Json = dict[str, Any]
MIN_I64 = reference.MIN_I64
MAX_I64 = reference.MAX_I64
MAX_MONEY = 21_000_000 * 100_000_000


# This is deliberately an authored list, not a projection of ``cases()``.  The
# inventory has an independently maintained copy and rejects omissions or
# substitutions even if a family total remains plausible.
REQUIRED_CASE_IDS = (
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

REVIEWED_CONSTANT_PROVENANCE = {
    "kind": "reviewed-fixed-synthetic",
    "origin": "source-authored bounded V6 bytes; Python hashlib BLAKE2b calculation",
    "notUpstream": True,
    "notLeanOrNative": True,
}
REVIEWED_SYNTHETIC_DIGESTS = {
    "zip229-all-pools": "38f48c6c86e8e9b67894a63e9a3ef3edeae02147758912b62f0b2a2a020f8b6c",
    "zip229-anchor-sapling-auth": "73381af045d98e1a76116cc131bce09c8e98f3bf6771429f3b3375d0072dad83",
    "zip229-anchor-sapling-signature": "b76b036d55beb03ea0ffa350bbd0b5182611ca2f5e21f3e4687148e59534c010",
    "zip229-mode-all": "c5bc7d696ac847c2c32e18dcb07ddb7438f7fffa747649c7d1a4054857dd6914",
}



def _compact(value: int) -> bytes:
    if value < 0 or value > (1 << 64) - 1:
        raise ValueError("CompactSize range")
    if value < 253:
        return bytes((value,))
    if value <= 0xffff:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xffffffff:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")
_NU63_MANIFEST_SHA256 = "adb0058bcb62d54745d1971e4033b09a87eae1700c8378c01d6146d983210665"
_NU63_INDEX_SHA256 = "a36723c2b93738aad13cc188eaafa899df49577c8b8008139506267adac4d0cf"
_H424_BLOCK_SHA256 = "2a620505b86d0f805c9a51d3688c31b0fa9b9e6d11b43d7eaf17e1996da957dc"
_H424_TRANSACTION_SHA256 = "8211bb0757e3efccf2b402650412dfecbe7d1c28de384e7f2960442cb695a1b1"
_H424_LOCATION = (1592, 16742)
_H424_SUFFIX_SHA256 = "49f79fe99fdf49573a729485aa8dd4562f9538e42f9eb18777c678a26d0b6d4b"
_H424_SUFFIX_LOCATION = (1614, 16742)



def _compact_at(source: bytes, at: int, limit: int, label: str) -> tuple[int, int]:
    if at >= limit:
        raise ValueError(f"{label}: missing CompactSize")
    marker = source[at]
    at += 1
    if marker < 253:
        return marker, at
    width = {253: 2, 254: 4, 255: 8}[marker]
    if at > limit - width:
        raise ValueError(f"{label}: truncated CompactSize")
    value = int.from_bytes(source[at:at + width], "little")
    if value < {2: 253, 4: 65_536, 8: 4_294_967_296}[width]:
        raise ValueError(f"{label}: noncanonical CompactSize")
    return value, at + width


def _shielded_suffix_start(source: bytes, start: int, limit: int) -> int:
    """Locate the Sapling-spend count using only original transparent wire bytes."""
    at = start + 20
    if at > limit:
        raise ValueError("V6 common header is truncated")
    inputs, at = _compact_at(source, at, limit, "transparent inputs")
    for _ in range(inputs):
        if at > limit - 36:
            raise ValueError("transparent input outpoint is truncated")
        at += 36
        script, at = _compact_at(source, at, limit, "transparent input script")
        if at > limit - script - 4:
            raise ValueError("transparent input body is truncated")
        at += script + 4
    outputs, at = _compact_at(source, at, limit, "transparent outputs")
    for _ in range(outputs):
        if at > limit - 8:
            raise ValueError("transparent output value is truncated")
        at += 8
        script, at = _compact_at(source, at, limit, "transparent output script")
        if at > limit - script:
            raise ValueError("transparent output script is truncated")
        at += script
    return at


def _h424_suffix(corpus: Path) -> tuple[bytes, bytes, Json]:
    manifest, index = corpus / "manifest.json", corpus / "prefix.index.jsonl"
    if sha256(manifest.read_bytes()).hexdigest() != _NU63_MANIFEST_SHA256:
        raise ValueError("NU6.3 manifest identity differs")
    index_raw = index.read_bytes()
    if sha256(index_raw).hexdigest() != _NU63_INDEX_SHA256:
        raise ValueError("NU6.3 prefix index identity differs")
    rows = [json.loads(line) for line in index_raw.decode("utf-8").splitlines()]
    row = next((item for item in rows if isinstance(item, dict) and item.get("height") == 424), None)
    if row is None or row.get("path") != "blocks/0000000424.raw" or row.get("rawSha256") != _H424_BLOCK_SHA256:
        raise ValueError("H424 prefix index binding differs")
    block = (corpus / row["path"]).read_bytes()
    if sha256(block).hexdigest() != _H424_BLOCK_SHA256:
        raise ValueError("H424 block identity differs")
    start, limit = _H424_LOCATION
    original = block[start:limit]
    if sha256(original).hexdigest() != _H424_TRANSACTION_SHA256:
        raise ValueError("H424 transaction identity differs")
    parsed = reference.parse(block, start, limit)
    if parsed.stop != limit:
        raise ValueError("H424 transaction is not an exact V6 interval")
    suffix_start = _shielded_suffix_start(block, start, limit)
    if not start + 20 <= suffix_start < limit:
        raise ValueError("H424 shielded suffix coordinate differs")
    if suffix_start != _H424_SUFFIX_LOCATION[0] or limit != _H424_SUFFIX_LOCATION[1]:
        raise ValueError("H424 shielded suffix coordinate differs")
    suffix = block[suffix_start:limit]
    if sha256(suffix).hexdigest() != _H424_SUFFIX_SHA256:
        raise ValueError("H424 shielded suffix identity differs")
    return block[start:start + 20], suffix, {
        "height": 424, "transactionIndex": 1, "transactionLocation": [start, limit],
        "blockSha256": _H424_BLOCK_SHA256, "transactionSha256": _H424_TRANSACTION_SHA256,
        "manifestSha256": _NU63_MANIFEST_SHA256, "indexSha256": _NU63_INDEX_SHA256,
        "originalShieldedSuffixLocation": list(_H424_SUFFIX_LOCATION), "suffixSha256": _H424_SUFFIX_SHA256,
    }


def _typed_multi_pool_source(corpus: Path) -> tuple[bytes, Json]:
    header, suffix, evidence = _h424_suffix(corpus)
    source = header + _compact(2) + _input(0x12) + _input(0x32) + _compact(2) + _output(0x52) + _output(0x72) + suffix
    parsed = reference.parse(source)
    if (len(parsed.inputs), len(parsed.outputs), len(parsed.orchard.actions), len(parsed.ironwood.actions)) != (2, 2, 2, 1):
        raise ValueError("H424 typed multi-pool splice geometry differs")
    if any(item.outpoint[:32] == b"\0" * 32 for item in parsed.inputs):
        raise ValueError("typed transparent splice lost non-null outpoints")
    return source, {**evidence, "sourceKind": "H424-immutable-suffix-authored-transparent-prefix",
                    "transparentInputs": 2, "transparentOutputs": 2}




def _marker(tag: int, width: int) -> bytes:
    return bytes((tag + offset) & 0xff for offset in range(width))


def _input(tag: int, *, script: bytes | None = None) -> bytes:
    script = _marker(tag + 0x30, 3) if script is None else script
    return (_marker(tag, 32) + (0x10203040 + tag).to_bytes(4, "little") + _compact(len(script)) + script
            + (0x50607080 + tag).to_bytes(4, "little"))

def _coinbase_input(*, script: bytes = b"\x51\0") -> bytes:
    # The outpoint is fully null (zero hash and final index); callers supply the
    # complete script so boundary fixtures preserve its original wire shape.
    return b"\0" * 32 + b"\xff" * 4 + _compact(len(script)) + script + (0x50607080).to_bytes(4, "little")



def _output(tag: int, *, value: int | None = None, script: bytes | None = None) -> bytes:
    script = _marker(tag + 0x40, 4) if script is None else script
    amount = 1000 + tag if value is None else value
    return amount.to_bytes(8, "little", signed=True) + _compact(len(script)) + script


def _spend(tag: int) -> bytes:
    return _marker(tag, 96)


def _sapling_output(tag: int, ciphertext_flip: int | None = None) -> bytes:
    result = bytearray(_marker(tag, 756))
    if ciphertext_flip is not None:
        if not 0 <= ciphertext_flip < 580:
            raise ValueError("Sapling ciphertext offset")
        result[96 + ciphertext_flip] ^= 1
    return bytes(result)


def _action(tag: int, ciphertext_flip: int | None = None) -> bytes:
    result = bytearray(_marker(tag, 820))
    if ciphertext_flip is not None:
        if not 0 <= ciphertext_flip < 580:
            raise ValueError("Action ciphertext offset")
        result[160 + ciphertext_flip] ^= 1
    return bytes(result)


def _component(actions: list[bytes], *, flags: int = 0, balance: int = 0, anchor: bytes | None = None,
               proof: bytes = b"", signatures: list[bytes] | None = None, binding: bytes | None = None) -> bytes:
    if not actions:
        return b"\0"
    if not 0 <= flags <= 0xff:
        raise ValueError("flag range")
    anchor = _marker(0x90, 32) if anchor is None else anchor
    signatures = [_marker(0xa0 + index * 0x10, 64) for index in range(len(actions))] if signatures is None else signatures
    binding = _marker(0xe0, 64) if binding is None else binding
    if len(anchor) != 32 or len(signatures) != len(actions) or any(len(item) != 64 for item in signatures) or len(binding) != 64:
        raise ValueError("component tail width")
    return (_compact(len(actions)) + b"".join(actions) + bytes((flags,)) + balance.to_bytes(8, "little", signed=True)
            + anchor + _compact(len(proof)) + proof + b"".join(signatures) + binding)


def v6_bytes(*, branch: int = 0x37A5165B, lock_time: int = 0x10213243, expiry_height: int = 0x54657687,
             inputs: list[bytes] | None = None, outputs: list[bytes] | None = None,
             spends: list[bytes] | None = None, sapling_outputs: list[bytes] | None = None,
             sapling_balance: int = 0, sapling_anchor: bytes | None = None,
             spend_proofs: list[bytes] | None = None, spend_signatures: list[bytes] | None = None,
             output_proofs: list[bytes] | None = None, sapling_binding: bytes | None = None,
             orchard_actions: list[bytes] | None = None, orchard_flags: int = 0, orchard_balance: int = 0,
             orchard_anchor: bytes | None = None, orchard_proof: bytes = b"", orchard_signatures: list[bytes] | None = None,
             orchard_binding: bytes | None = None, ironwood_actions: list[bytes] | None = None,
             ironwood_flags: int = 0, ironwood_balance: int = 0, ironwood_anchor: bytes | None = None,
             ironwood_proof: bytes = b"", ironwood_signatures: list[bytes] | None = None,
             ironwood_binding: bytes | None = None) -> bytes:
    """Serialize only source-authored fixture values; never serialize parsed data."""
    inputs, outputs = ([] if inputs is None else inputs), ([] if outputs is None else outputs)
    spends, sapling_outputs = ([] if spends is None else spends), ([] if sapling_outputs is None else sapling_outputs)
    orchard_actions, ironwood_actions = ([] if orchard_actions is None else orchard_actions), ([] if ironwood_actions is None else ironwood_actions)
    source = (reference.V6_VERSION_WORD.to_bytes(4, "little") + reference.V6_GROUP_ID.to_bytes(4, "little")
              + branch.to_bytes(4, "little") + lock_time.to_bytes(4, "little") + expiry_height.to_bytes(4, "little")
              + _compact(len(inputs)) + b"".join(inputs) + _compact(len(outputs)) + b"".join(outputs)
              + _compact(len(spends)) + b"".join(spends) + _compact(len(sapling_outputs)) + b"".join(sapling_outputs))
    if spends or sapling_outputs:
        sapling_anchor = _marker(0x71, 32) if sapling_anchor is None else sapling_anchor
        spend_proofs = [_marker(0x81 + 2 * index, 192) for index in range(len(spends))] if spend_proofs is None else spend_proofs
        spend_signatures = [_marker(0xa1 + 2 * index, 64) for index in range(len(spends))] if spend_signatures is None else spend_signatures
        output_proofs = [_marker(0xc1 + 2 * index, 192) for index in range(len(sapling_outputs))] if output_proofs is None else output_proofs
        sapling_binding = _marker(0xe1, 64) if sapling_binding is None else sapling_binding
        if (len(sapling_anchor) != 32 or len(spend_proofs) != len(spends) or len(spend_signatures) != len(spends)
                or len(output_proofs) != len(sapling_outputs) or any(len(item) != 192 for item in (*spend_proofs, *output_proofs))
                or any(len(item) != 64 for item in spend_signatures) or len(sapling_binding) != 64):
            raise ValueError("Sapling tail width")
        source += sapling_balance.to_bytes(8, "little", signed=True)
        if spends:
            source += sapling_anchor
        source += b"".join(spend_proofs) + b"".join(spend_signatures) + b"".join(output_proofs) + sapling_binding
    return source + _component(orchard_actions, flags=orchard_flags, balance=orchard_balance,
                               anchor=orchard_anchor, proof=orchard_proof, signatures=orchard_signatures,
                               binding=orchard_binding) + _component(ironwood_actions, flags=ironwood_flags,
                               balance=ironwood_balance, anchor=ironwood_anchor, proof=ironwood_proof,
                               signatures=ironwood_signatures, binding=ironwood_binding)


def _v5_counterpath(anchor: bytes) -> bytes:
    """Minimal V5 spend-bearing witness retained only as a positive V5 control."""
    return ((0x80000005).to_bytes(4, "little") + (0x26A7270A).to_bytes(4, "little")
            + (0x37A5165B).to_bytes(4, "little") + b"\0" * 8 + b"\0\0" + b"\x01" + _spend(0x12)
            + b"\0" + (0).to_bytes(8, "little", signed=True) + anchor + _marker(0x41, 192)
            + _marker(0x51, 64) + _marker(0x61, 64) + b"\0")


def _request(identifier: str, raw: bytes, operation: str, signing: Json | None = None, *, job: int = 229,
             occurrence: int = 0, request: int | None = None, start: int = 0, limit: int | None = None) -> Json:
    return {"id": identifier, "job": job, "occurrence": occurrence, "request": request,
            "sourceHex": raw.hex(), "start": start, "limit": len(raw) if limit is None else limit,
            "operation": operation, "signing": signing}


def _expected(request: Json) -> Json:
    try:
        answer = reference.evaluate(request)
    except reference.ReferenceError as error:
        return {"expectedRefusal": {"kind": error.kind, "code": error.code}}
    return {"expected": {"classification": answer["classification"], "digest": answer["digest"],
                         "domain": {"rootStage": answer["tree"]["stage"],
                                    "personalization": answer["tree"]["personalization"]}}}


def _case(identifier: str, family: str, raw: bytes, operation: str, signing: Json | None = None, *,
          job: int = 229, occurrence: int = 0, request: int | None = None, start: int = 0,
          limit: int | None = None, metadata: Json | None = None, provenance: Json | None = None) -> Json:
    fixture = _request(identifier, raw, operation, signing, job=job, occurrence=occurrence, request=request,
                       start=start, limit=limit)
    row = {"id": identifier, "family": family, "request": fixture, **_expected(fixture),
           "metadata": {} if metadata is None else metadata,
           "provenance": deepcopy(REVIEWED_CONSTANT_PROVENANCE if provenance is None else provenance)}
    return row


def _signing(target: str, index: int | None, hash_type: int | None, previous: list[Json]) -> Json:
    return {"target": target, "inputIndex": index, "hashType": hash_type, "previousOutputs": previous}


def _previous(values: tuple[int, int] = (41, 10_000_044)) -> list[Json]:
    return [{"value": values[0], "scriptPubKey": "51"}, {"value": values[1], "scriptPubKey": "a914" + "22" * 20 + "87"}]


def _rich(*, sapling_anchor: bytes | None = None, orchard_anchor: bytes | None = None,
          ironwood_anchor: bytes | None = None, script: bytes | None = None,
          spend_proof: bytes | None = None, sapling_output_proof: bytes | None = None,
          spend_signature: bytes | None = None, sapling_binding: bytes | None = None,
          orchard_signature: bytes | None = None, orchard_binding: bytes | None = None,
          ironwood_signature: bytes | None = None, ironwood_binding: bytes | None = None,
          sapling_ciphertext_flip: int | None = None, orchard_ciphertext_flip: int | None = None,
          ironwood_ciphertext_flip: int | None = None, orchard_proof: bytes | None = None,
          ironwood_proof: bytes | None = None, branch: int = 0x37A5165B) -> bytes:
    return v6_bytes(branch=branch, inputs=[_input(0x11, script=script), _input(0x21)],
                    outputs=[_output(0x31), _output(0x41)], spends=[_spend(0x51), _spend(0x61)],
                    sapling_outputs=[_sapling_output(0x71, sapling_ciphertext_flip), _sapling_output(0x81)],
                    sapling_balance=-37, sapling_anchor=sapling_anchor or _marker(0x91, 32),
                    spend_proofs=[spend_proof or _marker(0xa1, 192), _marker(0xb1, 192)],
                    spend_signatures=[spend_signature or _marker(0xc1, 64), _marker(0xd1, 64)],
                    output_proofs=[sapling_output_proof or _marker(0xe1, 192), _marker(0xf1, 192)],
                    sapling_binding=sapling_binding or _marker(0x01, 64),
                    orchard_actions=[_action(0x21, orchard_ciphertext_flip), _action(0x31)], orchard_flags=0x03,
                    orchard_balance=73, orchard_anchor=orchard_anchor or _marker(0x41, 32),
                    orchard_proof=orchard_proof or _marker(0x51, 9),
                    orchard_signatures=[orchard_signature or _marker(0x61, 64), _marker(0x71, 64)],
                    orchard_binding=orchard_binding or _marker(0x81, 64),
                    ironwood_actions=[_action(0x91, ironwood_ciphertext_flip)], ironwood_flags=0x07,
                    ironwood_balance=-79, ironwood_anchor=ironwood_anchor or _marker(0xa1, 32),
                    ironwood_proof=ironwood_proof or _marker(0xb1, 11),
                    ironwood_signatures=[ironwood_signature or _marker(0xc1, 64)],
                    ironwood_binding=ironwood_binding or _marker(0xd1, 64))


def _assert_refusal(row: Json, kind: str, code: str) -> None:
    if row.get("expectedRefusal") != {"kind": kind, "code": code}:
        raise AssertionError(f"{row['id']}: intended {kind}:{code} guard was not reached")


def cases(corpus: Path) -> list[Json]:
    """Return deterministic raw/exact requests for the ordinary ZIP 229 gate.

    Each row has ``id``, ``family``, exact JSONL ``request``, either ``expected``
    or ``expectedRefusal``, ``metadata``, and truthful ``provenance``.  The
    request shape is the ZIP-244 shape: ``id/job/occurrence/request/sourceHex/``
    ``start/limit/operation/signing``.
    ``corpus`` must be the immutable Nu6.3 corpus root; its H424 source suffix
    is independently pinned before building the typed transparent mode fixtures.
    """
    empty = v6_bytes(lock_time=0x01020304, expiry_height=0xA1B2C3D4)
    transparent = v6_bytes(inputs=[_input(0x02)], outputs=[_output(0x12)])
    spend_only = v6_bytes(spends=[_spend(0x22)], sapling_balance=-1, sapling_anchor=_marker(0x32, 32),
                           spend_proofs=[_marker(0x42, 192)], spend_signatures=[_marker(0x52, 64)],
                           sapling_binding=_marker(0x62, 64))
    output_only = v6_bytes(sapling_outputs=[_sapling_output(0x72)], sapling_balance=0,
                            output_proofs=[_marker(0x82, 192)], sapling_binding=_marker(0x92, 64))
    sapling_both = v6_bytes(spends=[_spend(0xa2)], sapling_outputs=[_sapling_output(0xb2)], sapling_balance=1,
                            sapling_anchor=_marker(0xc2, 32), spend_proofs=[_marker(0xd2, 192)],
                            spend_signatures=[_marker(0xe2, 64)], output_proofs=[_marker(0xf2, 192)],
                            sapling_binding=_marker(0x02, 64))
    orchard_only = v6_bytes(orchard_actions=[_action(0x13)], orchard_flags=3, orchard_balance=-2,
                            orchard_anchor=_marker(0x23, 32), orchard_proof=_marker(0x33, 7))
    ironwood_only = v6_bytes(ironwood_actions=[_action(0x43)], ironwood_flags=7, ironwood_balance=2,
                             ironwood_anchor=_marker(0x53, 32), ironwood_proof=_marker(0x63, 7))
    dual = v6_bytes(orchard_actions=[_action(0x73)], orchard_flags=1, orchard_anchor=_marker(0x83, 32),
                    orchard_proof=_marker(0x93, 3), ironwood_actions=[_action(0xa3), _action(0xb3)],
                    ironwood_flags=6, ironwood_anchor=_marker(0xc3, 32), ironwood_proof=_marker(0xd3, 5))
    input_free_outputs = v6_bytes(outputs=[_output(0x92)])
    coinbase = v6_bytes(inputs=[_coinbase_input()])
    reader_amounts = (
        ("negative", -1), ("zero", 0), ("max-money", MAX_MONEY),
        ("over-max-money", MAX_MONEY + 1), ("i64-max", MAX_I64),
    )
    reader_coinbase_scripts = (
        ("valid-min", b"\x51\0"), ("valid-max", b"\x51" + b"\0" * 99),
        ("empty", b""), ("one-byte", b"\x51"), ("overlong", b"\x51" + b"\0" * 100),
        ("noncanonical-0101", b"\x01\x01"),
    )
    shared_action = _action(0xe3)
    identical_unequal_actions = v6_bytes(orchard_actions=[shared_action], orchard_flags=1, orchard_anchor=_marker(0xf3, 32),
                                          orchard_proof=_marker(0x13, 3), ironwood_actions=[shared_action, shared_action],
                                          ironwood_flags=2, ironwood_anchor=_marker(0x23, 32), ironwood_proof=_marker(0x33, 5))
    rich = _rich()
    typed_rich, typed_suffix = _typed_multi_pool_source(corpus)
    single_context = v6_bytes(inputs=[_input(0x03), _input(0x13)], outputs=[_output(0x23)])
    previous = _previous()
    shielded = _signing("shielded", None, None, previous)
    upstream_raw = bytes.fromhex("0600008098b684d8d90a19770000000001000000000000000000")
    upstream_digest = "78296c68a370c2e1f058d997c81c7b011c4562c52fc5ca2994ad59cd179fbe9e"
    upstream_provenance = {
        "kind": "frozen-upstream-literal",
        "origin": "zcash_primitives 0.31.0 src/transaction/tests.rs:37-98",
        "resolvedManifest": "crates.io zcash_primitives 0.31.0",
        "sourceSha256": "2213f6f74f19b08bcc44bc32670400218924df77cfb27aac89ee72ba9e7bbd0c",
        "encoded": upstream_raw.hex(),
        "expectedDigest": upstream_digest,
        "expectationScope": "empty Nu7 V6 txid and shielded signature; no auth literal",
    }
    upstream_txid = _case("zip229-upstream-nu7-empty-txid", "upstream-literal", upstream_raw, "txid",
                          metadata={"branch": "Nu7", "headerDigest": "199b8446da5a9247711a94527997d7e87c31dfe5e8efb4b34d020a2aee8ee1c5"},
                          provenance=upstream_provenance)
    upstream_signature = _case("zip229-upstream-nu7-empty-shielded", "upstream-literal", upstream_raw,
                               "signature", _signing("shielded", None, None, []), request=0,
                               metadata={"branch": "Nu7", "equalToTxidBecauseNoTransparentBundle": True},
                               provenance=upstream_provenance)
    for row in (upstream_txid, upstream_signature):
        if row.get("expected", {}).get("digest") != upstream_digest:
            raise AssertionError(f"{row['id']}: frozen upstream digest differs")
        row["literal"] = {"digest": upstream_digest, "source": upstream_provenance["origin"]}
    coinbase_transparent = _case("zip229-coinbase-transparent-refused", "checked-context", coinbase, "signature",
                                 _signing("transparent", 0, 1, []), request=69)
    _assert_refusal(coinbase_transparent, "context", "transparent-target")

    rows = [
        upstream_txid,
        upstream_signature,
        _case("zip229-empty-txid", "presence", empty, "txid", metadata={"shape": [0, 0, 0, 0, 0], "ironwoodZeroCount": True}),
        _case("zip229-empty-auth", "presence", empty, "authorization", metadata={"shape": [0, 0, 0, 0, 0]}),
        _case("zip229-empty-shielded", "presence", empty, "signature", _signing("shielded", None, None, []), request=1,
              metadata={"shape": [0, 0, 0, 0, 0]}),
        _case("zip229-transparent-only", "presence", transparent, "txid", metadata={"shape": [1, 1, 0, 0, 0]}),
        _case("zip229-input-free-transparent-outputs-shielded", "presence", input_free_outputs, "signature",
              _signing("shielded", None, None, []), request=3,
              metadata={"shape": [0, 1, 0, 0, 0], "transparentInputs": 0, "transparentOutputs": 1}),
        _case("zip229-coinbase-shielded-empty-previous", "presence", coinbase, "signature",
              _signing("shielded", None, None, []), request=4,
              metadata={"shape": [1, 0, 0, 0, 0], "coinbase": True, "emptyPreviousOutputs": True}),
        coinbase_transparent,
        _case("zip229-sapling-spend-only", "presence", spend_only, "txid", metadata={"shape": [0, 0, 1, 0, 0]}),
        _case("zip229-sapling-output-only", "presence", output_only, "txid", metadata={"shape": [0, 0, 0, 1, 0], "noSyntheticAnchor": True}),
        _case("zip229-sapling-both", "presence", sapling_both, "txid", metadata={"shape": [0, 0, 1, 1, 0]}),
        _case("zip229-orchard-only", "presence", orchard_only, "txid", metadata={"shape": [0, 0, 0, 0, 1]}),
        _case("zip229-ironwood-only", "presence", ironwood_only, "txid", metadata={"shape": [0, 0, 0, 0, 1], "pool": "ironwood"}),
        _case("zip229-dual-actions", "presence", dual, "txid", metadata={"shape": [0, 0, 0, 0, 3], "pools": [1, 2]}),
        _case("zip229-pool-identical-actions-unequal-counts", "presence", identical_unequal_actions, "txid",
              metadata={"sharedActionPayload": True, "orchardActions": 1, "ironwoodActions": 2}),
        _case("zip229-all-pools", "presence", rich, "txid", metadata={"shape": [2, 2, 2, 2, 3], "multiPool": True}),
        _case("zip229-all-pools-auth", "presence", rich, "authorization"),
        _case("zip229-all-pools-shielded", "presence", rich, "signature", shielded, request=2),
    ]
    backing = b"\x91\x92\x93\x94\x95\x96\x97" + rich + b"\xe1\xe2\xe3"
    rows.append(_case("zip229-nonzero-prefix", "interval", backing, "txid", start=7, limit=7 + len(rich), occurrence=3,
                      metadata={"surroundingBytes": True, "restrictedLimit": True}))
    replacement = b"\x63" * 7 + rich + b"\x2a" * 5
    rows.append(_case("zip229-replaced-surroundings", "interval", replacement, "txid", start=7,
                      limit=7 + len(rich), occurrence=3))
    rows.append(_case("zip229-trailing-bytes", "interval", upstream_raw + b"\xa5\xa6", "txid",
                      metadata={"intendedBoundary": "wire.trailing-bytes"}))

    other = v6_bytes(ironwood_actions=[_action(0x06)], ironwood_flags=4, ironwood_anchor=_marker(0x16, 32),
                     ironwood_proof=_marker(0x26, 3))
    distinct_source = rich + other
    rows.extend((
        _case("zip229-occurrence-first", "occurrence", distinct_source, "txid", occurrence=1, start=0, limit=len(rich),
              metadata={"distinctOccurrence": True, "sourceOccurrence": 0}),
        _case("zip229-occurrence-second", "occurrence", distinct_source, "txid", occurrence=2, start=len(rich), limit=len(distinct_source),
              metadata={"distinctOccurrence": True, "sourceOccurrence": 1}),
    ))
    identical_source = rich + rich
    rows.extend((
        _case("zip229-occurrence-identical-first", "occurrence", identical_source, "txid", occurrence=8, start=0, limit=len(rich),
              metadata={"identicalWireDistinctOccurrence": True, "sourceOccurrence": 0}),
        _case("zip229-occurrence-identical-second", "occurrence", identical_source, "txid", occurrence=9, start=len(rich), limit=len(identical_source),
              metadata={"identicalWireDistinctOccurrence": True, "sourceOccurrence": 1}),
    ))

    anchor_specs = (
        ("sapling", lambda: _rich(sapling_anchor=_marker(0x92, 32)), "anchorSapling"),
        ("orchard", lambda: _rich(orchard_anchor=_marker(0x42, 32)), "anchorOrchard"),
        ("ironwood", lambda: _rich(ironwood_anchor=_marker(0xa2, 32)), "anchorIronwood"),
    )
    for pool, source, field in anchor_specs:
        changed = source()
        rows.extend((
            _case(f"zip229-anchor-{pool}-txid", "anchor-placement", changed, "txid", metadata={"baseline": "zip229-all-pools", "field": field, "expectedRelation": "txid-unchanged-auth-changes"}),
            _case(f"zip229-anchor-{pool}-auth", "anchor-placement", changed, "authorization", metadata={"baseline": "zip229-all-pools", "field": field, "expectedRelation": "auth-changes"}),
            _case(f"zip229-anchor-{pool}-signature", "anchor-placement", changed, "signature", shielded, request=31,
                  metadata={"baseline": "zip229-all-pools", "field": field, "expectedRelation": "signature-unchanged"}),
        ))

    opaque_specs = (
        ("zip229-proof-auth-only", lambda: _rich(spend_proof=_marker(0xa2, 192))),
        ("zip229-spend-sig-auth-only", lambda: _rich(spend_signature=_marker(0xc2, 64))),
        ("zip229-binding-auth-only", lambda: _rich(sapling_binding=_marker(0x02, 64))),
        ("zip229-script-auth-only", lambda: _rich(script=b"\x51\x52\x53")),
        ("zip229-sapling-output-proof-auth-only", lambda: _rich(sapling_output_proof=_marker(0xe2, 192))),
        ("zip229-orchard-proof-auth-only", lambda: _rich(orchard_proof=_marker(0x52, 9))),
        ("zip229-orchard-sig-auth-only", lambda: _rich(orchard_signature=_marker(0x62, 64))),
        ("zip229-orchard-binding-auth-only", lambda: _rich(orchard_binding=_marker(0x82, 64))),
        ("zip229-ironwood-proof-auth-only", lambda: _rich(ironwood_proof=_marker(0xb2, 11))),
        ("zip229-ironwood-sig-auth-only", lambda: _rich(ironwood_signature=_marker(0xc2, 64))),
        ("zip229-ironwood-binding-auth-only", lambda: _rich(ironwood_binding=_marker(0xd2, 64))),
    )
    for identifier, source in opaque_specs:
        changed = source()
        rows.append(_case(f"{identifier}-txid", "opaque-auth", changed, "txid",
                          metadata={"baseline": "zip229-all-pools", "expectedRelation": "txid-unchanged-auth-changes"}))
        rows.append(_case(f"{identifier}-auth", "opaque-auth", changed, "authorization",
                          metadata={"baseline": "zip229-all-pools", "expectedRelation": "auth-changes"}))

    for pool in ("sapling", "orchard", "ironwood"):
        for boundary in (51, 52, 563, 564, 579):
            changed = _rich(**{f"{pool}_ciphertext_flip": boundary})
            rows.append(_case(f"zip229-{pool}-ciphertext-{boundary:03d}", "ciphertext", changed, "txid",
                              metadata={"baseline": "zip229-all-pools", "pool": pool, "ciphertextOffset": boundary,
                                        "expectedRelation": "txid-changes"}))

    rows.extend((
        _case("zip229-flags-disabled", "raw-flags", v6_bytes(
            orchard_actions=[_action(0x05)], orchard_flags=0, orchard_anchor=_marker(0x15, 32),
            ironwood_actions=[_action(0x25)], ironwood_flags=0, ironwood_anchor=_marker(0x35, 32)), "txid",
              metadata={"rawFlagWitness": "disabled-bits-retained", "nativeRestriction": "not-inferred-from-case"}),
        _case("zip229-flags-bit2", "raw-flags", v6_bytes(orchard_actions=[_action(0x15)], orchard_flags=4,
              orchard_anchor=_marker(0x25, 32), ironwood_actions=[_action(0x35)], ironwood_flags=4,
              ironwood_anchor=_marker(0x45, 32)), "txid", metadata={"rawFlagWitness": "bit2"}),
        _case("zip229-flags-high-bit", "raw-flags", v6_bytes(orchard_actions=[_action(0x55)], orchard_flags=0x83,
              orchard_anchor=_marker(0x65, 32), ironwood_actions=[_action(0x75)], ironwood_flags=0x87,
              ironwood_anchor=_marker(0x85, 32)), "txid", metadata={"rawFlagWitness": "reserved-high-bit"}),
        _case("zip229-balance-extrema", "signed-fields", v6_bytes(spends=[_spend(0x16)], sapling_balance=MIN_I64,
              sapling_anchor=_marker(0x26, 32), orchard_actions=[_action(0x36)], orchard_balance=MAX_I64,
              orchard_anchor=_marker(0x46, 32), ironwood_actions=[_action(0x56)], ironwood_balance=MIN_I64,
              ironwood_anchor=_marker(0x66, 32)), "txid", metadata={"signedScalars": [MIN_I64, MAX_I64]}),
    ))

    for label, proof in (("zero", b""), ("short", b"\xaa"), ("long", _marker(0xbb, 253))):
        source = v6_bytes(orchard_actions=[_action(0x38)], orchard_flags=1, orchard_anchor=_marker(0x48, 32),
                          orchard_proof=proof)
        rows.append(_case(f"zip229-raw-proof-{label}-txid", "raw-proof-length", source, "txid",
                          metadata={"pool": "orchard", "proofLength": len(proof)}))
        rows.append(_case(f"zip229-raw-proof-{label}-auth", "raw-proof-length", source, "authorization",
                          metadata={"pool": "orchard", "proofLength": len(proof)}))
    for label, value in reader_amounts:
        rows.append(_case(f"zip229-reader-output-{label}", "typed-reader-boundary",
                          v6_bytes(outputs=[_output(0x12, value=value)]), "txid",
                          metadata={"transparentOutputValue": value}))
    for label, script in reader_coinbase_scripts:
        rows.append(_case(f"zip229-reader-coinbase-{label}", "typed-reader-boundary",
                          v6_bytes(inputs=[_coinbase_input(script=script)]), "txid",
                          metadata={"coinbaseScriptHex": script.hex(), "fullNullOutpoint": True}))
    rows.append(_case("zip229-reader-mixed-null-short", "typed-reader-boundary",
                      v6_bytes(inputs=[_input(0x12), _coinbase_input(script=b"\x51")]), "txid"))
    zero_hash_prevout = bytes(32) + _input(0x12, script=b"\x51")[32:]
    rows.append(_case("zip229-reader-zero-hash-nonnull-outpoint", "typed-reader-boundary",
                      v6_bytes(inputs=[zero_hash_prevout]), "txid"))

    h424_first_output = _output(0x52)
    h424_overmoney = typed_rich.replace(h424_first_output, _output(0x52, value=MAX_MONEY + 1), 1)
    if typed_rich.count(h424_first_output) != 1 or h424_overmoney == typed_rich:
        raise ValueError("H424 over-money transparent-prefix mutation site is not unique")
    rows.append(_case("zip229-h424-overmoney-transparent-prefix", "typed-reader-boundary", h424_overmoney,
                      "txid", metadata={"transparentOutputValue": MAX_MONEY + 1,
                                        "h424AuthenticatedSuffix": typed_suffix}))


    for name, tag in (("all", 1), ("none", 2), ("single", 3), ("acp-all", 0x81), ("acp-none", 0x82), ("acp-single", 0x83)):
        rows.append(_case(f"zip229-mode-{name}", "transparent-modes", typed_rich, "signature",
                          _signing("transparent", 1, tag, previous), request=40 + tag,
                          metadata={"hashType": tag, "multiInputOutput": True, "multiPool": True,
                                    "typedSuffix": typed_suffix}))
    first_output = h424_first_output
    earlier_sequence = (0x50607080 + 0x12).to_bytes(4, "little")
    if typed_rich.count(first_output) != 1 or typed_rich.count(earlier_sequence) != 1:
        raise ValueError("typed signing mode mutation site is not unique")
    edited_output = typed_rich.replace(first_output, _output(0x52, value=9821), 1)
    edited_sequence = typed_rich.replace(earlier_sequence, b"\x01\x34\x89\xab", 1)
    for label, tag, source, resolved in (
        ("none-edited-output", 2, edited_output, previous),
        ("single-edited-other-output", 3, edited_output, previous),
        ("acp-all-edited-other-context", 0x81, typed_rich, [{"value": 208, "scriptPubKey": "52"}, previous[1]]),
        ("none-edited-sequence", 2, edited_sequence, previous),
    ):
        rows.append(_case(f"zip229-mode-{label}", "transparent-modes", source, "signature",
                          _signing("transparent", 1, tag, resolved), request=200 + tag))
    invalid = (
        ("zip229-context-negative-hash", rich, _signing("transparent", 1, -1, previous), "hash-type-width"),
        ("zip229-context-wide-hash", rich, _signing("transparent", 1, 256, previous), "hash-type-width"),
        ("zip229-context-undefined-04", rich, _signing("transparent", 1, 4, previous), "undefined-hash-type"),
        ("zip229-context-index", rich, _signing("transparent", 2, 1, previous), "input-index"),
        ("zip229-context-single-missing", single_context, _signing("transparent", 1, 3, previous), "single-missing-output"),
        ("zip229-context-acp-single-missing", single_context, _signing("transparent", 1, 0x83, previous), "single-missing-output"),
        ("zip229-context-previous-short", rich, _signing("transparent", 1, 1, previous[:1]), "previous-output-count"),
        ("zip229-context-previous-long", rich, _signing("transparent", 1, 1, previous + [previous[0]]), "previous-output-count"),
        ("zip229-context-value-low", rich, _signing("transparent", 1, 1, _previous((MIN_I64 - 1, 9))), "previous-output-value"),
        ("zip229-context-value-high", rich, _signing("transparent", 1, 1, _previous((9, MAX_I64 + 1))), "previous-output-value"),
        ("zip229-context-target", rich, _signing("opaque", 1, 1, previous), "target"),
    )
    for identifier, source, signing, code in invalid:
        row = _case(identifier, "checked-context", source, "signature", signing, request=70)
        _assert_refusal(row, "context", code)
        rows.append(row)

    for label, value in (("min", MIN_I64), ("negative", -37), ("zero", 0), ("max", MAX_I64)):
        rows.append(_case(f"zip229-signed-previous-{label}", "signed-previous-output", typed_rich, "signature",
                          _signing("transparent", 1, 1, _previous((41, value))), request=80,
                          metadata={"selectedValue": value, "nativeRestriction": "checked-by-source-properties"}))

    unknown = _rich(branch=0xA5A5A5A5)
    rows.append(_case("zip229-unknown-branch-raw", "branch", unknown, "txid",
                      metadata={"rawDigestSuccess": True, "nativeRestriction": "unknown-consensus-branch"}))
    v5_first, v5_second = _v5_counterpath(_marker(0x71, 32)), _v5_counterpath(_marker(0x72, 32))
    rows.append({"id": "zip229-v5-anchor-counterpath", "family": "v5-counterpath",
                 "request": {"id": "zip229-v5-anchor-counterpath", "job": 229, "occurrence": 0, "request": None,
                             "sourceHex": v5_first.hex(), "start": 0, "limit": len(v5_first),
                             "operation": "txid", "signing": None},
                 "expected": {"counterpath": "v5-anchor-remains-effecting", "baselineSourceHex": v5_first.hex(),
                              "mutationSourceHex": v5_second.hex()}, "metadata": {"separateVersion": 5,
                              "expectedRelation": "v5-txid-changes-for-anchor"},
                 "provenance": {"kind": "source-authored-v5-positive-counterpath", "notAV6Request": True}})
    for row in rows:
        digest = REVIEWED_SYNTHETIC_DIGESTS.get(row["id"])
        if digest is None:
            continue
        if row.get("expected", {}).get("digest") != digest:
            raise AssertionError(f"{row['id']}: independently calculated fixed digest differs")
        row["reviewedDigest"] = {"digest": digest, **REVIEWED_CONSTANT_PROVENANCE}
    identifiers = tuple(row["id"] for row in rows)
    if identifiers != REQUIRED_CASE_IDS:
        raise AssertionError(f"ZIP229 source fixture inventory/order differs: {identifiers!r}")
    return rows
