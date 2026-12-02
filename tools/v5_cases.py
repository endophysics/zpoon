"""Independent V5 / ZIP 225 source-byte reader and deterministic fixtures.

This module deliberately reads the source layout directly.  It does not invoke Lean,
Zebra, zcash_primitives, or a production layout helper.  The only reused helper is
``sprout_cases._compact``, the generic canonical CompactSize encoder used by the
older independent fixture readers.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
from pathlib import Path
from typing import Any

from sprout_cases import _compact


Json = dict[str, Any]

V5_VERSION_WORD = 0x80000005
V5_GROUP_ID = 0x26A7270A
V6_VERSION_WORD = 0x80000006
V6_GROUP_ID = 0xD884B698
V4_VERSION_WORD = 0x80000004
V4_GROUP_ID = 0x892F2085
V3_VERSION_WORD = 0x80000003
V3_GROUP_ID = 0x03C48270
ZEBRA_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"
ZCASH_PRIMITIVES_VERSION = "0.31.0"

SAPLING_SPEND_EFFECT_BYTES = 96
SAPLING_OUTPUT_EFFECT_BYTES = 756
SAPLING_PROOF_BYTES = 192
SAPLING_SIGNATURE_BYTES = 64
ORCHARD_ACTION_BYTES = 820
ORCHARD_SIGNATURE_BYTES = 64

VECTOR_MAIN_687113 = Path("vendor/zebra/zebra-test/src/vectors/block-main-1-687-113.txt")
VECTOR_TEST_842421 = Path("vendor/zebra/zebra-test/src/vectors/block-test-1-842-421.txt")
VECTOR_TEST_842468 = Path("vendor/zebra/zebra-test/src/vectors/block-test-1-842-468.txt")

# These anchors deliberately bind both the textual vector and decoded original block.
# Selected transaction extents were observed by this reader from the bounded block body.
_ORIGINAL_ANCHORS = {
    VECTOR_MAIN_687113: {
        "textSha256": "0003fe3e22ed3adc390b36df6c0ef76e42f78b7c4075a67b7f9f1cfb5c60d444",
        "rawSha256": "04fc64dfeea5f8f321018b74dbf63d59a6b97416752b7c57391e20a208d88229",
        "bytes": 11730,
        "transactions": 10,
        "focus": {"index": 8, "location": [6976, 9353],
                  "sha256": "1f117e7c325c2b69ba5347be51b1a8062811c8463a00411ff16e6889711b1150"},
    },
    VECTOR_TEST_842421: {
        "textSha256": "b17a74ab48373f511dec578ff474bfaf227c7b55a9afe91ad9c40595e7fb5ea4",
        "rawSha256": "d0a3527c87773aaaa061320e5eb9ced29966cd1649e0eb0dce0b5365c41c70d1",
        "bytes": 12367,
        "transactions": 2,
        "focus": {"index": 1, "location": [1690, 12367],
                  "sha256": "96f9312032f60936fc56b3ac07d03108f3d432b9af506688ab8968397f1c21d1"},
    },
    VECTOR_TEST_842468: {
        "textSha256": "06a91ceaabc818a3a3192a8fe5d93dee1ac28e4ce731d48cd2a9516341a2bdac",
        "rawSha256": "78544791980941e172d0dd807b21f8fbe3c763ecd85bfa9d47d21a363400693e",
        "bytes": 12022,
        "transactions": 2,
        "focus": {"index": 1, "location": [1690, 12022],
                  "sha256": "9b8bc9dd7397d18b056a2800da167c2ab2018a42b9cfbdd2695e87e3ddc7df63"},
    },
}


def _fail(detail: str) -> None:
    raise ValueError(f"V5 source fixture: {detail}")


def _span(start: int, stop: int) -> list[int]:
    return [start, stop]


def _bounded(source: bytes, start: int, limit: int, width: int, label: str) -> tuple[bytes, int]:
    stop = start + width
    if stop > limit:
        _fail(f"truncated {label}")
    return source[start:stop], stop


def _opaque(source: bytes, start: int, stop: int) -> Json:
    return {"location": _span(start, stop), "wireHex": source[start:stop].hex()}


def _word(source: bytes, start: int, limit: int, label: str, *, signed: bool = False) -> tuple[Json, int]:
    wire, stop = _bounded(source, start, limit, 4, label)
    return {"location": _span(start, stop), "wireHex": wire.hex(),
            "value": int.from_bytes(wire, "little", signed=signed)}, stop


def _int64(source: bytes, start: int, limit: int, label: str) -> tuple[Json, int]:
    wire, stop = _bounded(source, start, limit, 8, label)
    return {"location": _span(start, stop), "wireHex": wire.hex(),
            "value": int.from_bytes(wire, "little", signed=True)}, stop


def _read_compact(source: bytes, start: int, limit: int, label: str) -> tuple[Json, int]:
    lead, stop = _bounded(source, start, limit, 1, f"{label} CompactSize")
    marker = lead[0]
    if marker < 253:
        return {"location": _span(start, stop), "wireHex": lead.hex(), "value": marker}, stop
    width = {253: 2, 254: 4, 255: 8}[marker]
    payload, stop = _bounded(source, stop, limit, width, f"{label} CompactSize payload")
    value = int.from_bytes(payload, "little")
    minimum = {2: 253, 4: 0x10000, 8: 0x100000000}[width]
    if value < minimum:
        _fail(f"noncanonical {label} CompactSize")
    return {"location": _span(start, stop), "wireHex": source[start:stop].hex(), "value": value}, stop


def _feasible(count: int, remaining: int, minimum: int, label: str) -> None:
    """Reject a count that cannot fit before creating a count-sized Python list."""
    if count > remaining // minimum:
        _fail(f"{label} count cannot fit the remaining source")


def _parse_input(source: bytes, start: int, limit: int, position: int) -> tuple[Json, int]:
    item_start = start
    previous_hash_wire, start = _bounded(source, start, limit, 32, "transparent previous hash")
    previous_index, start = _word(source, start, limit, "transparent previous index")
    script_length, start = _read_compact(source, start, limit, "transparent input script length")
    script_start = start
    script, start = _bounded(source, start, limit, script_length["value"], "transparent input script")
    sequence, start = _word(source, start, limit, "transparent sequence")
    return {
        "index": position,
        "location": _span(item_start, start),
        "wireHex": source[item_start:start].hex(),
        "previousHash": _opaque(source, item_start, item_start + 32),
        "previousIndex": previous_index,
        "scriptSigLength": script_length,
        "scriptSig": _opaque(source, script_start, script_start + len(script)),
        "sequence": sequence,
    }, start


def _parse_output(source: bytes, start: int, limit: int, position: int) -> tuple[Json, int]:
    item_start = start
    value, start = _int64(source, start, limit, "transparent output value")
    script_length, start = _read_compact(source, start, limit, "transparent output script length")
    script_start = start
    script, start = _bounded(source, start, limit, script_length["value"], "transparent output script")
    return {
        "index": position,
        "location": _span(item_start, start),
        "wireHex": source[item_start:start].hex(),
        "value": value,
        "scriptPubKeyLength": script_length,
        "scriptPubKey": _opaque(source, script_start, script_start + len(script)),
    }, start


def _parse_sapling_spend(source: bytes, start: int, limit: int, index: int) -> tuple[Json, int]:
    effect_start = start
    wire, stop = _bounded(source, start, limit, SAPLING_SPEND_EFFECT_BYTES, "Sapling spend effect")
    return {
        "index": index,
        "location": _span(effect_start, stop),
        "wireHex": wire.hex(),
        "cv": _opaque(source, effect_start, effect_start + 32),
        "nullifier": _opaque(source, effect_start + 32, effect_start + 64),
        "rk": _opaque(source, effect_start + 64, stop),
        "proof": None,
        "spendAuthSig": None,
    }, stop


def _parse_sapling_output(source: bytes, start: int, limit: int, index: int) -> tuple[Json, int]:
    effect_start = start
    wire, stop = _bounded(source, start, limit, SAPLING_OUTPUT_EFFECT_BYTES, "Sapling output effect")
    return {
        "index": index,
        "location": _span(effect_start, stop),
        "wireHex": wire.hex(),
        "cv": _opaque(source, effect_start, effect_start + 32),
        "cmu": _opaque(source, effect_start + 32, effect_start + 64),
        "ephemeralKey": _opaque(source, effect_start + 64, effect_start + 96),
        "encryptedCiphertext": _opaque(source, effect_start + 96, effect_start + 676),
        "outCiphertext": _opaque(source, effect_start + 676, stop),
        "proof": None,
    }, stop


def _parse_orchard_action(source: bytes, start: int, limit: int, index: int) -> tuple[Json, int]:
    action_start = start
    wire, stop = _bounded(source, start, limit, ORCHARD_ACTION_BYTES, "Orchard action")
    return {
        "index": index,
        "location": _span(action_start, stop),
        "wireHex": wire.hex(),
        "cv": _opaque(source, action_start, action_start + 32),
        "nullifier": _opaque(source, action_start + 32, action_start + 64),
        "rk": _opaque(source, action_start + 64, action_start + 96),
        "cmx": _opaque(source, action_start + 96, action_start + 128),
        "ephemeralKey": _opaque(source, action_start + 128, action_start + 160),
        "encryptedCiphertext": _opaque(source, action_start + 160, action_start + 740),
        "outCiphertext": _opaque(source, action_start + 740, stop),
        "spendAuthSig": None,
    }, stop


def _native_projection(view: Json) -> Json:
    """The deliberately narrow, byte-derived native comparison spelling."""
    transparent = view["transparent"]
    sapling_raw = view["sapling"]
    orchard_raw = view["orchard"]
    sapling: Json | None
    if sapling_raw["spendCount"]["value"] or sapling_raw["outputCount"]["value"]:
        sapling = {
            "valueBalance": sapling_raw["valueBalance"]["value"],
            "spends": [{"nullifier": item["nullifier"]["wireHex"],
                        "anchor": sapling_raw["sharedAnchor"]["wireHex"]}
                       for item in sapling_raw["spends"]],
            "outputs": [item["cmu"]["wireHex"] for item in sapling_raw["outputs"]],
        }
    else:
        sapling = None
    orchard: Json | None
    if orchard_raw["actionCount"]["value"]:
        orchard = {
            "flags": orchard_raw["flags"]["value"],
            "valueBalance": orchard_raw["valueBalance"]["value"],
            "anchor": orchard_raw["anchor"]["wireHex"],
            "proofLength": orchard_raw["proofLength"]["value"],
            "actions": [{"nullifier": item["nullifier"]["wireHex"], "cmx": item["cmx"]["wireHex"]}
                        for item in orchard_raw["actions"]],
        }
    else:
        orchard = None
    return {
        "versionWord": view["versionWord"]["value"],
        "groupId": view["groupId"]["value"],
        "branchId": view["branchId"]["value"],
        "lockTime": view["lockTime"]["value"],
        "expiryHeight": view["expiryHeight"]["value"],
        "inputs": [item["wireHex"] for item in transparent["inputs"]],
        "outputs": [{"value": item["value"]["value"], "scriptPubKey": item["scriptPubKey"]["wireHex"]}
                    for item in transparent["outputs"]],
        "sapling": sapling,
        "orchard": orchard,
    }


def parse_v5(source: bytes, start: int, limit: int) -> Json:
    """Parse one bounded, flagged V5 transaction directly from its source bytes.

    ``start`` and ``limit`` are source coordinates, with ``limit`` exclusive.  The
    result always preserves source-relative, half-open locations.  It is a raw
    source grammar: no branch enum, MoneyRange, point, flag, proof, signature, or
    contextual admission check is performed.
    """
    if not isinstance(source, bytes):
        raise TypeError("V5 source fixture: source must be bytes")
    if not isinstance(start, int) or not isinstance(limit, int):
        raise TypeError("V5 source fixture: start and limit must be integers")
    if start < 0 or limit < start or limit > len(source):
        _fail("invalid bounded source interval")
    transaction_start = start
    version_word, start = _word(source, start, limit, "V5 version word")
    if version_word["value"] != V5_VERSION_WORD:
        _fail("V5 parser was supplied a non-V5 version word")
    group_id, start = _word(source, start, limit, "V5 version group ID")
    if group_id["value"] != V5_GROUP_ID:
        _fail("V5 parser was supplied a non-V5 version group ID")
    branch_id, start = _word(source, start, limit, "V5 consensus branch ID")
    lock_time, start = _word(source, start, limit, "V5 lock time")
    expiry_height, start = _word(source, start, limit, "V5 expiry height")

    input_count, start = _read_compact(source, start, limit, "transparent input count")
    _feasible(input_count["value"], limit - start, 41, "transparent input")
    inputs = []
    for index in range(input_count["value"]):
        item, start = _parse_input(source, start, limit, index)
        inputs.append(item)

    output_count, start = _read_compact(source, start, limit, "transparent output count")
    _feasible(output_count["value"], limit - start, 9, "transparent output")
    outputs = []
    for index in range(output_count["value"]):
        item, start = _parse_output(source, start, limit, index)
        outputs.append(item)

    spend_count, start = _read_compact(source, start, limit, "Sapling spend count")
    _feasible(spend_count["value"], limit - start, SAPLING_SPEND_EFFECT_BYTES, "Sapling spend")
    spends = []
    for index in range(spend_count["value"]):
        item, start = _parse_sapling_spend(source, start, limit, index)
        spends.append(item)

    output_effect_count, start = _read_compact(source, start, limit, "Sapling output count")
    _feasible(output_effect_count["value"], limit - start, SAPLING_OUTPUT_EFFECT_BYTES, "Sapling output")
    sapling_outputs = []
    for index in range(output_effect_count["value"]):
        item, start = _parse_sapling_output(source, start, limit, index)
        sapling_outputs.append(item)

    value_balance: Json | None = None
    shared_anchor: Json | None = None
    binding_signature: Json | None = None
    if spends or sapling_outputs:
        value_balance, start = _int64(source, start, limit, "Sapling value balance")
        if spends:
            anchor_start = start
            _, start = _bounded(source, start, limit, 32, "Sapling shared anchor")
            shared_anchor = _opaque(source, anchor_start, start)
        for index, spend in enumerate(spends):
            proof_start = start
            _, start = _bounded(source, start, limit, SAPLING_PROOF_BYTES, "Sapling spend proof")
            spend["proof"] = {"index": index, **_opaque(source, proof_start, start)}
        for index, spend in enumerate(spends):
            signature_start = start
            _, start = _bounded(source, start, limit, SAPLING_SIGNATURE_BYTES, "Sapling spend authorization signature")
            spend["spendAuthSig"] = {"index": index, **_opaque(source, signature_start, start)}
        for index, output in enumerate(sapling_outputs):
            proof_start = start
            _, start = _bounded(source, start, limit, SAPLING_PROOF_BYTES, "Sapling output proof")
            output["proof"] = {"index": index, **_opaque(source, proof_start, start)}
        signature_start = start
        _, start = _bounded(source, start, limit, SAPLING_SIGNATURE_BYTES, "Sapling binding signature")
        binding_signature = _opaque(source, signature_start, start)

    action_count, start = _read_compact(source, start, limit, "Orchard action count")
    _feasible(action_count["value"], limit - start, ORCHARD_ACTION_BYTES, "Orchard action")
    actions = []
    for index in range(action_count["value"]):
        item, start = _parse_orchard_action(source, start, limit, index)
        actions.append(item)

    flags: Json | None = None
    orchard_balance: Json | None = None
    orchard_anchor: Json | None = None
    proof_length: Json | None = None
    orchard_proof: Json | None = None
    orchard_binding_signature: Json | None = None
    if actions:
        flags_start = start
        flag_wire, start = _bounded(source, start, limit, 1, "Orchard flags")
        flags = {"location": _span(flags_start, start), "wireHex": flag_wire.hex(), "value": flag_wire[0]}
        orchard_balance, start = _int64(source, start, limit, "Orchard value balance")
        anchor_start = start
        _, start = _bounded(source, start, limit, 32, "Orchard anchor")
        orchard_anchor = _opaque(source, anchor_start, start)
        proof_length, start = _read_compact(source, start, limit, "Orchard proof length")
        proof_start = start
        _, start = _bounded(source, start, limit, proof_length["value"], "Orchard aggregate proof")
        orchard_proof = _opaque(source, proof_start, start)
        for index, action in enumerate(actions):
            signature_start = start
            _, start = _bounded(source, start, limit, ORCHARD_SIGNATURE_BYTES, "Orchard action authorization signature")
            action["spendAuthSig"] = {"index": index, **_opaque(source, signature_start, start)}
        signature_start = start
        _, start = _bounded(source, start, limit, ORCHARD_SIGNATURE_BYTES, "Orchard binding signature")
        orchard_binding_signature = _opaque(source, signature_start, start)

    view: Json = {
        "start": transaction_start,
        "limit": limit,
        "stop": start,
        "classification": "exact" if start == limit else "prefix",
        "source": _opaque(source, transaction_start, start),
        "trailing": _opaque(source, start, limit),
        "versionWord": version_word,
        "groupId": group_id,
        "branchId": branch_id,
        "lockTime": lock_time,
        "expiryHeight": expiry_height,
        "transparent": {
            "inputCount": input_count,
            "inputs": inputs,
            "outputCount": output_count,
            "outputs": outputs,
        },
        "sapling": {
            "spendCount": spend_count,
            "spends": spends,
            "outputCount": output_effect_count,
            "outputs": sapling_outputs,
            "valueBalance": value_balance,
            "sharedAnchor": shared_anchor,
            "bindingSig": binding_signature,
        },
        "orchard": {
            "actionCount": action_count,
            "actions": actions,
            "flags": flags,
            "valueBalance": orchard_balance,
            "anchor": orchard_anchor,
            "proofLength": proof_length,
            "proof": orchard_proof,
            "bindingSig": orchard_binding_signature,
        },
    }
    view["nativeProjection"] = _native_projection(view)
    return view


def _wire(field: Json | None) -> bytes:
    if field is None:
        return b""
    return bytes.fromhex(field["wireHex"])


def _v5_bytes(*, branch_id: int, lock_time: int, expiry_height: int,
              inputs: list[Json], outputs: list[Json], spends: list[Json], sapling_outputs: list[Json],
              sapling_balance: int = 0, sapling_anchor: Json | None = None,
              sapling_binding: Json | None = None, actions: list[Json] | None = None,
              orchard_flags: int = 0, orchard_balance: int = 0, orchard_anchor: Json | None = None,
              orchard_proof: bytes | None = None, orchard_binding: Json | None = None) -> bytes:
    """Assemble a raw V5 representation from reader-observed field records only."""
    actions = [] if actions is None else actions
    for name, value in (("branch ID", branch_id), ("lock time", lock_time), ("expiry height", expiry_height)):
        if not 0 <= value <= 0xFFFFFFFF:
            _fail(f"{name} is outside uint32")
    if not -(1 << 63) <= sapling_balance < (1 << 63) or not -(1 << 63) <= orchard_balance < (1 << 63):
        _fail("synthetic signed balance is outside int64")
    if not 0 <= orchard_flags <= 0xFF:
        _fail("synthetic Orchard flags are outside one byte")
    if any(len(_wire(item)) == 0 for item in inputs + outputs):
        _fail("synthetic transparent component is missing original wire bytes")
    if any(len(_wire(item)) != SAPLING_SPEND_EFFECT_BYTES for item in spends):
        _fail("synthetic Sapling spend effect width differs")
    if any(len(_wire(item)) != SAPLING_OUTPUT_EFFECT_BYTES for item in sapling_outputs):
        _fail("synthetic Sapling output effect width differs")
    if any(len(_wire(item)) != ORCHARD_ACTION_BYTES for item in actions):
        _fail("synthetic Orchard action width differs")

    raw = (V5_VERSION_WORD.to_bytes(4, "little") + V5_GROUP_ID.to_bytes(4, "little")
           + branch_id.to_bytes(4, "little") + lock_time.to_bytes(4, "little")
           + expiry_height.to_bytes(4, "little") + _compact(len(inputs))
           + b"".join(_wire(item) for item in inputs) + _compact(len(outputs))
           + b"".join(_wire(item) for item in outputs) + _compact(len(spends))
           + b"".join(_wire(item) for item in spends) + _compact(len(sapling_outputs))
           + b"".join(_wire(item) for item in sapling_outputs))
    if spends or sapling_outputs:
        if sapling_binding is None:
            _fail("nonempty synthetic Sapling bundle lacks a binding signature")
        raw += sapling_balance.to_bytes(8, "little", signed=True)
        if spends:
            if sapling_anchor is None or len(_wire(sapling_anchor)) != 32:
                _fail("synthetic Sapling spends lack one original shared anchor")
            raw += _wire(sapling_anchor)
        for item in spends:
            if item["proof"] is None or len(_wire(item["proof"])) != SAPLING_PROOF_BYTES:
                _fail("synthetic Sapling spend lacks an original proof")
            raw += _wire(item["proof"])
        for item in spends:
            if item["spendAuthSig"] is None or len(_wire(item["spendAuthSig"])) != SAPLING_SIGNATURE_BYTES:
                _fail("synthetic Sapling spend lacks an original authorization signature")
            raw += _wire(item["spendAuthSig"])
        for item in sapling_outputs:
            if item["proof"] is None or len(_wire(item["proof"])) != SAPLING_PROOF_BYTES:
                _fail("synthetic Sapling output lacks an original proof")
            raw += _wire(item["proof"])
        if len(_wire(sapling_binding)) != SAPLING_SIGNATURE_BYTES:
            _fail("synthetic Sapling binding signature width differs")
        raw += _wire(sapling_binding)

    raw += _compact(len(actions)) + b"".join(_wire(item) for item in actions)
    if actions:
        if orchard_anchor is None or orchard_binding is None or orchard_proof is None:
            _fail("nonempty synthetic Orchard bundle lacks original tail material")
        if len(_wire(orchard_anchor)) != 32 or len(_wire(orchard_binding)) != ORCHARD_SIGNATURE_BYTES:
            _fail("synthetic Orchard tail width differs")
        raw += bytes((orchard_flags,)) + orchard_balance.to_bytes(8, "little", signed=True) + _wire(orchard_anchor)
        raw += _compact(len(orchard_proof)) + orchard_proof
        for item in actions:
            if item["spendAuthSig"] is None or len(_wire(item["spendAuthSig"])) != ORCHARD_SIGNATURE_BYTES:
                _fail("synthetic Orchard action lacks an original authorization signature")
            raw += _wire(item["spendAuthSig"])
        raw += _wire(orchard_binding)
    return raw


def _legacy_v1_empty(lock_time: int) -> bytes:
    return (1).to_bytes(4, "little") + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little")


def _effective_v2_empty(raw_word: int, lock_time: int) -> bytes:
    return raw_word.to_bytes(4, "little") + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little") + _compact(0)

def _v4_empty(lock_time: int, expiry_height: int) -> bytes:
    return (V4_VERSION_WORD.to_bytes(4, "little") + V4_GROUP_ID.to_bytes(4, "little")
            + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little")
            + expiry_height.to_bytes(4, "little") + (0).to_bytes(8, "little", signed=True)
            + _compact(0) + _compact(0) + _compact(0))


def _v3_empty(lock_time: int, expiry_height: int) -> bytes:
    return (V3_VERSION_WORD.to_bytes(4, "little") + V3_GROUP_ID.to_bytes(4, "little")
            + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little")
            + expiry_height.to_bytes(4, "little") + _compact(0))


def _block_header_and_transactions(block: bytes) -> tuple[bytes, int, list[tuple[int, int]]]:
    """Locate V5 transaction occurrences in a pinned all-V5 vector block."""
    if len(block) < 140:
        _fail("truncated original block header")
    solution, after_solution_length = _read_compact(block, 140, len(block), "block Equihash solution length")
    header_stop = after_solution_length + solution["value"]
    if header_stop > len(block):
        _fail("truncated original Equihash solution")
    count, offset = _read_compact(block, header_stop, len(block), "block transaction count")
    locations: list[tuple[int, int]] = []
    for _ in range(count["value"]):
        view = parse_v5(block, offset, len(block))
        locations.append((offset, view["stop"]))
        offset = view["stop"]
    if offset != len(block):
        _fail("pinned original block has bytes after its transaction count")
    return block[:header_stop], count["value"], locations


def _original(root: Path, path: Path) -> Json:
    anchor = _ORIGINAL_ANCHORS[path]
    text = (root / path).read_text(encoding="utf-8")
    raw = bytes.fromhex(text.strip())
    observed = (hashlib.sha256(text.encode()).hexdigest(), hashlib.sha256(raw).hexdigest(), len(raw))
    if observed != (anchor["textSha256"], anchor["rawSha256"], anchor["bytes"]):
        _fail(f"pinned original {path.name} differs from its source anchor")
    header, transaction_count, locations = _block_header_and_transactions(raw)
    focus = anchor["focus"]
    if transaction_count != anchor["transactions"] or list(locations[focus["index"]]) != focus["location"]:
        _fail(f"pinned original {path.name} differs from its observed transaction framing")
    transaction = raw[slice(*focus["location"])]
    if hashlib.sha256(transaction).hexdigest() != focus["sha256"]:
        _fail(f"pinned original {path.name} differs from its observed focus transaction")
    view = parse_v5(raw, *focus["location"])
    return {
        "path": path,
        "raw": raw,
        "header": header,
        "transactionLocations": locations,
        "focus": view,
        "provenance": {
            "kind": "pinned-zebra-original-v5-block",
            "distribution": {"repository": "https://github.com/ZcashFoundation/zebra", "revision": ZEBRA_PIN,
                             "path": str(path), "textSha256": anchor["textSha256"]},
            "parentBlock": {"rawSha256": anchor["rawSha256"], "decodedBytes": anchor["bytes"],
                            "transactionCount": transaction_count},
            "transactionIndex": focus["index"],
            "transactionLocation": focus["location"],
            "transactionSha256": focus["sha256"],
            "observedContents": {
                "transparentInputs": view["transparent"]["inputCount"]["value"],
                "transparentOutputs": view["transparent"]["outputCount"]["value"],
                "saplingSpends": view["sapling"]["spendCount"]["value"],
                "saplingOutputs": view["sapling"]["outputCount"]["value"],
                "orchardActions": view["orchard"]["actionCount"]["value"],
                "orchardProofLength": None if view["orchard"]["proofLength"] is None
                else view["orchard"]["proofLength"]["value"],
            },
            "extraction": "The independent reader located the transaction by the block CompactSize count and V5 source extents.",
        },
    }


def _case(identifier: str, family: str, source: bytes, start: int, limit: int, *,
          classification: str, provenance: Json, native: Json | None = None,
          controls: list[Json] | None = None, contextual: Json | None = None) -> Json:
    view = parse_v5(source, start, limit)
    if bytes.fromhex(view["source"]["wireHex"]) != source[start:view["stop"]]:
        _fail(f"{identifier}: source reconstruction differs")
    if classification == "exact" and view["stop"] != limit:
        _fail(f"{identifier}: exact case left a suffix")
    if classification == "prefix" and (start == 0 or limit != view["stop"]):
        _fail(f"{identifier}: prefix case does not use a nonzero bounded interval")
    if classification == "trailing" and view["stop"] >= limit:
        _fail(f"{identifier}: trailing case has no selected suffix")
    exact = "accepted" if view["stop"] == limit else "rejected-trailing"
    return {
        "id": identifier,
        "family": family,
        "outcome": "raw-accepted",
        "raw": source,
        "input": {"sourceHex": source.hex(), "start": start, "limit": limit},
        "expected": {
            "classification": classification,
            "prefix": {"outcome": "accepted", "stop": view["stop"]},
            "exact": {"outcome": exact},
            "source": view,
            "nativeProjection": view["nativeProjection"],
        },
        "provenance": provenance,
        "native": native,
        "contextual": contextual,
        "negativeRecords": [] if controls is None else controls,
    }

def _budget_case(identifier: str, source: bytes, budget: Json, *, outcome: str, provenance: Json) -> Json:
    """Attach an explicit operational budget to an otherwise source-valid raw case."""
    case = _case(identifier, "budget", source, 0, len(source), classification="exact",
                 provenance=provenance, native=None)
    required = {"inputs", "outputs", "spends", "saplingOutputs", "actions", "orchardProofBytes"}
    if set(budget) != required or any(not isinstance(value, int) or value < 0 for value in budget.values()):
        _fail(f"{identifier}: explicit budget spelling differs")
    if outcome not in {"accepted", "resource-refused"}:
        _fail(f"{identifier}: unknown budget outcome")
    case["budget"] = budget
    case["expected"]["budget"] = {"outcome": outcome}
    return case


def _negative(identifier: str, family: str, source: bytes, start: int, limit: int, *,
              expected_error: str, provenance: Json) -> Json:
    try:
        parse_v5(source, start, limit)
    except ValueError as error:
        if str(error) != f"V5 source fixture: {expected_error}":
            _fail(f"{identifier}: error changed to {error}")
    else:
        _fail(f"{identifier}: malformed source was accepted")
    return {
        "id": identifier,
        "family": family,
        "outcome": "raw-rejected",
        "raw": source,
        "input": {"sourceHex": source.hex(), "start": start, "limit": limit},
        "expected": {"classification": "rejected", "rawError": expected_error},
        "provenance": provenance,
        "native": None,
        "negativeRecords": [],
    }


def _negative_association(view: Json, *, kind: str, path: tuple[Any, ...]) -> Json:
    record = deepcopy(view)
    target: Any = record
    for key in path[:-1]:
        target = target[key]
    if isinstance(target[path[-1]], str):
        value = target[path[-1]]
        target[path[-1]] = ("0" if value[0] != "0" else "1") + value[1:]
    else:
        _fail(f"association negative {kind} did not target a hexadecimal wire field")
    return {"id": kind, "kind": "source-association-disagreement", "record": record,
            "expectedOutcome": "sourceMismatch"}


def _mutated_control(view: Json, identifier: str, mutate) -> Json:
    record = deepcopy(view)
    mutate(record)
    if record == view:
        _fail(f"{identifier} control did not alter the source record")
    return {"id": identifier, "kind": "source-projection-disagreement", "record": record,
            "expectedOutcome": "sourceMismatch"}


def _swapped_association(view: Json, *, kind: str, left: Json, right: Json) -> Json:
    record = deepcopy(view)
    # This is intentionally an old-association claim against a source whose physical bytes were swapped.
    if kind == "sapling-proof-index":
        record["sapling"]["spends"][0]["proof"], record["sapling"]["spends"][1]["proof"] = (
            record["sapling"]["spends"][1]["proof"], record["sapling"]["spends"][0]["proof"])
    elif kind == "orchard-signature-index":
        record["orchard"]["actions"][0]["spendAuthSig"], record["orchard"]["actions"][1]["spendAuthSig"] = (
            record["orchard"]["actions"][1]["spendAuthSig"], record["orchard"]["actions"][0]["spendAuthSig"])
    else:
        _fail(f"unknown association swap {kind}")
    if record == view or left == right:
        _fail(f"{kind} control did not alter an asymmetric association")
    return {"id": f"{kind}-old-association", "kind": "source-association-disagreement", "record": record,
            "expectedOutcome": "sourceMismatch"}


def _sample_components(originals: list[Json]) -> Json:
    main, spend_orchard, all_bundles = originals
    # Parse all original V5 transaction slices, not only the recorded focus, so the
    # synthetic variants retain multiple independently observed real records.
    def every(parent: Json) -> list[Json]:
        return [parse_v5(parent["raw"], start, stop) for start, stop in parent["transactionLocations"]]
    main_all, spend_all, bundle_all = (every(item) for item in originals)
    spend_source = spend_orchard["focus"]
    output_source = main["focus"]
    action_source = spend_orchard["focus"]
    transparent_source = bundle_all[0]
    non_coinbase_inputs = [
        item for transaction in [*main_all, *spend_all, *bundle_all]
        for item in transaction["transparent"]["inputs"]
        if not (item["previousHash"]["wireHex"] == "00" * 32
                and item["previousIndex"]["value"] == 0xFFFFFFFF)
    ]
    if len(spend_source["sapling"]["spends"]) < 2 or len(output_source["sapling"]["outputs"]) < 2:
        _fail("pinned originals lack distinct Sapling records for asymmetric fixtures")
    if len(action_source["orchard"]["actions"]) < 2:
        _fail("pinned original lacks distinct Orchard records for asymmetric fixtures")
    if len(non_coinbase_inputs) < 2 or not transparent_source["transparent"]["outputs"]:
        _fail("pinned originals lack non-coinbase transparent records for native-positive synthetic fixtures")
    return {
        "branch": spend_source["branchId"]["value"],
        "inputs": non_coinbase_inputs[:2],
        "outputs": [transparent_source["transparent"]["outputs"][0],
                    *output_source["transparent"]["outputs"][:2]],
        "spends": spend_source["sapling"]["spends"][:2],
        "saplingOutputs": output_source["sapling"]["outputs"][:2],
        "saplingAnchor": spend_source["sapling"]["sharedAnchor"],
        "saplingBinding": spend_source["sapling"]["bindingSig"],
        "actions": action_source["orchard"]["actions"][:2],
        "orchardFlags": action_source["orchard"]["flags"]["value"],
        "orchardAnchor": action_source["orchard"]["anchor"],
        "orchardProof": _wire(action_source["orchard"]["proof"]),
        "orchardBinding": action_source["orchard"]["bindingSig"],
        "componentSources": {
            "spends": spend_orchard["provenance"], "outputs": main["provenance"],
            "actions": spend_orchard["provenance"], "transparent": all_bundles["provenance"],
        },
    }


def _synthetic_provenance(kind: str, samples: Json, **extra: Any) -> Json:
    return {
        "kind": kind,
        "sourceComponents": samples["componentSources"],
        "proofDisposition": "Opaque proof and signature bytes are reader-compatible source records only; no proof or signature validity is claimed.",
        **extra,
    }


def _mixed_case(identifier: str, header: bytes, transactions: list[bytes], v5_index: int,
                provenance: Json, *, comparison_controls: bool = False) -> Json:
    if not 0 <= v5_index < len(transactions):
        _fail("mixed framing V5 index is outside the transaction list")
    count_wire = _compact(len(transactions))
    block = header + count_wire + b"".join(transactions)
    offset = len(header) + len(count_wire)
    records = []
    for index, wire in enumerate(transactions):
        word = int.from_bytes(wire[:4], "little")
        classification = {
            1: "v1",
            5: "effective-v2",
            V3_VERSION_WORD: "v3",
            V4_VERSION_WORD: "v4",
            V5_VERSION_WORD: "v5",
        }.get(word, "unsupported")
        records.append({"index": index, "classification": classification,
                        "location": _span(offset, offset + len(wire)), "wireHex": wire.hex()})
        offset += len(wire)
    if records[v5_index]["classification"] != "v5":
        _fail("mixed framing focus does not contain a V5 transaction")
    v5_occurrences = []
    for record in records:
        if record["classification"] != "v5":
            continue
        start, stop = record["location"]
        source = parse_v5(block, start, stop)
        if (source["start"], source["limit"], source["stop"], source["source"]["location"],
                source["source"]["wireHex"]) != (start, stop, stop, _span(start, stop), record["wireHex"]):
            _fail("mixed framing V5 occurrence does not reconstruct its original interval")
        v5_occurrences.append({"index": record["index"], "location": _span(start, stop),
                               "wireHex": record["wireHex"], "source": source})
    if not v5_occurrences:
        _fail("mixed framing block has no V5 occurrence")
    block_controls = []
    if comparison_controls:
        if len(v5_occurrences) < 2:
            _fail("multiple-V5 comparator controls require two V5 occurrences")
        block_controls = [
            {"id": "v5-occurrence-copied-view", "outcome": "comparisonMismatch"},
            {"id": "v5-occurrence-substituted-payload-corrected-coordinates", "outcome": "comparisonMismatch"},
            {"id": "v5-occurrence-swapped-views", "outcome": "comparisonMismatch"},
            {"id": "v5-occurrence-missing-index", "outcome": "comparisonMismatch"},
            {"id": "v5-occurrence-duplicated-index", "outcome": "comparisonMismatch"},
            {"id": "v5-occurrence-enclosing-raw-byte", "outcome": "comparisonMismatch"},
        ]
    start, limit = records[v5_index]["location"]
    case = _case(identifier, "mixed-format-framing", block, start, limit, classification="prefix",
                 provenance={**provenance, "transactionCount": len(transactions), "v5Index": v5_index,
                             "v5Indices": [item["index"] for item in v5_occurrences],
                             "v5Location": _span(start, limit),
                             "followingTransaction": v5_index + 1 < len(transactions),
                             "transactionRecords": records, "v5Occurrences": v5_occurrences,
                             "blockControls": block_controls},
                 native=None)
    case["blockTransactions"] = records
    case["v5Occurrences"] = v5_occurrences
    case["blockControls"] = block_controls
    if v5_index + 1 < len(records):
        case["negativeRecords"].append(_mutated_control(
            case["expected"]["source"], "following-transaction-consumed",
            lambda record: record.__setitem__("stop", record["stop"] + 1)))
    return case


def _truncations(base: bytes, provenance: Json) -> list[Json]:
    view = parse_v5(base, 0, len(base))
    boundaries = {
        "common": view["expiryHeight"]["location"][1],
        "transparent-inputs": view["transparent"]["inputCount"]["location"][1],
        "transparent-outputs": view["transparent"]["outputCount"]["location"][1],
        "sapling-spends": view["sapling"]["spendCount"]["location"][1],
        "sapling-outputs": view["sapling"]["outputCount"]["location"][1],
        "sapling-tail": view["sapling"]["bindingSig"]["location"][1],
        "orchard-actions": view["orchard"]["actionCount"]["location"][1],
        "orchard-proof": view["orchard"]["proof"]["location"][1],
        "orchard-tail": view["orchard"]["bindingSig"]["location"][1],
    }
    cases = []
    for name, boundary in boundaries.items():
        if boundary <= 1:
            _fail(f"truncation boundary {name} has no preceding byte")
        truncated = base[:boundary - 1]
        try:
            parse_v5(truncated, 0, len(truncated))
        except ValueError as error:
            expected_error = str(error).removeprefix("V5 source fixture: ")
        else:
            _fail(f"truncation before {name} was accepted")
        cases.append(_negative(f"v5-truncated-{name}", "truncation-boundary", truncated, 0, len(truncated),
                               expected_error=expected_error,
                               provenance={**provenance, "boundary": name, "removedAt": boundary - 1}))
    return cases


def _validate_cases(rows: list[Json]) -> None:
    ids = [item["id"] for item in rows]
    if len(ids) != len(set(ids)):
        _fail("fixture IDs are not unique")
    required_families = {
        "original-zebra-v5", "presence", "indexing", "scalars", "proof-length", "compactsize-bounds",
        "trailing", "mixed-format-framing", "dispatch", "truncation-boundary", "order-association", "budget",
    }
    missing = required_families - {item["family"] for item in rows}
    if missing:
        _fail(f"required fixture families are absent: {sorted(missing)}")
    accepted = [item for item in rows if item["outcome"] == "raw-accepted"]
    rejected = [item for item in rows if item["outcome"] == "raw-rejected"]
    if not accepted or not rejected:
        _fail("fixture corpus lacks accepted or intentional rejected cases")
    classifications = {item["expected"]["classification"] for item in accepted}
    if not {"exact", "prefix", "trailing"} <= classifications:
        _fail("fixture corpus lacks exact, bounded-prefix, or trailing classification")
    native_positive = [item for item in accepted if item["native"] and item["native"].get("expectation") == "success"]
    if not native_positive:
        _fail("fixture corpus lacks reader-positive cases")
    observed = {"transparent": False, "saplingSpend": False, "saplingOutput": False, "orchard": False}
    for item in native_positive:
        projection = item["expected"]["nativeProjection"]
        observed["transparent"] |= bool(projection["inputs"] or projection["outputs"])
        observed["saplingSpend"] |= bool(projection["sapling"] and projection["sapling"]["spends"])
        observed["saplingOutput"] |= bool(projection["sapling"] and projection["sapling"]["outputs"])
        observed["orchard"] |= bool(projection["orchard"] and projection["orchard"]["actions"])
        if set(projection) != {"versionWord", "groupId", "branchId", "lockTime", "expiryHeight", "inputs",
                               "outputs", "sapling", "orchard"}:
            _fail(f"{item['id']}: native projection spelling changed")
    if not all(observed.values()):
        _fail(f"reader-positive corpus lacks observed bundle kind: {observed}")
    controls = {control["id"] for item in accepted for control in item["negativeRecords"]}
    required_controls = {
        "sapling-proof-index-old-association", "orchard-signature-index-old-association",
        "embedded-common-word-order", "output-only-balance-absent", "shared-anchor-repeat",
        "spurious-authorization-count", "v4-style-interleave", "orchard-proof-derived-from-actions",
        "branch-normalized", "reserved-flag-normalized", "orchard-action-omitted",
        "following-transaction-consumed",
    }
    if not required_controls <= controls:
        _fail(f"fixture corpus lacks source-association/layout controls: {sorted(required_controls - controls)}")
    mixed = [item for item in accepted if item["family"] == "mixed-format-framing"]
    multi_v5 = [item for item in mixed if len(item.get("v5Occurrences", [])) >= 2]
    required_block_controls = {
        "v5-occurrence-copied-view", "v5-occurrence-substituted-payload-corrected-coordinates",
        "v5-occurrence-swapped-views", "v5-occurrence-missing-index",
        "v5-occurrence-duplicated-index", "v5-occurrence-enclosing-raw-byte",
    }
    if not multi_v5:
        _fail("mixed framing corpus lacks a multiple-V5 occurrence case")
    mixed_classifications = {
        record["classification"] for item in mixed for record in item.get("blockTransactions", [])
    }
    if not {"v1", "effective-v2", "v3", "v4", "v5"} <= mixed_classifications:
        _fail("mixed framing corpus lacks explicit V1/effective-V2/V3/V4/V5 neighbors")
    scenarios = {item["provenance"].get("scenario") for item in multi_v5}
    if not {"minimal-two-empty-v5-distinct-scalars", "rich-v3-neighbor-distinct-v5-shapes"} <= scenarios:
        _fail("mixed framing corpus lacks minimal or rich multiple-V5 coverage")
    for item in multi_v5:
        occurrences = item.get("v5Occurrences")
        if not (isinstance(occurrences, list) and all(
                isinstance(occurrence, dict)
                and set(occurrence) == {"index", "location", "wireHex", "source"}
                and type(occurrence["index"]) is int
                and isinstance(occurrence["location"], list) and len(occurrence["location"]) == 2
                and all(type(value) is int for value in occurrence["location"])
                and isinstance(occurrence["wireHex"], str)
                and isinstance(occurrence["source"], dict)
                for occurrence in occurrences)):
            _fail(f"{item['id']}: multiple-V5 source occurrences are malformed")
        if item["provenance"].get("v5Occurrences") != occurrences:
            _fail(f"{item['id']}: multiple-V5 provenance differs from source occurrences")
    declared_block_controls = {
        control["id"] for item in multi_v5 for control in item.get("blockControls", [])
        if isinstance(control, dict) and control.get("outcome") == "comparisonMismatch"
    }
    if not required_block_controls <= declared_block_controls:
        _fail("mixed framing corpus lacks required V5 cross-occurrence comparator controls")
    budget_cases = [item for item in accepted if item["family"] == "budget"]
    if [item["expected"]["budget"]["outcome"] for item in budget_cases] != ["accepted", "resource-refused"]:
        _fail("fixture corpus lacks ordered source-fitting and insufficient budget controls")


def cases(root: Path) -> list[Json]:
    """Return deterministic raw grammar cases; no production parser supplies expected data."""
    originals = [_original(root, path) for path in (VECTOR_MAIN_687113, VECTOR_TEST_842421, VECTOR_TEST_842468)]
    main, spend_orchard, all_bundles = originals
    samples = _sample_components(originals)
    branch = samples["branch"]

    original_cases = []
    for identifier, parent in (("v5-original-mainnet-sapling", main),
                               ("v5-original-testnet-spend-orchard", spend_orchard),
                               ("v5-original-testnet-all-bundles", all_bundles)):
        focus = parent["focus"]
        original_cases.append(_case(identifier, "original-zebra-v5", parent["raw"], focus["start"], focus["limit"],
                                    classification="exact", provenance=parent["provenance"],
                                    native={"expectation": "success", "mode": "exact",
                                            "transactionHex": focus["source"]["wireHex"],
                                            "basis": "Pinned original Zebra block transaction; native observer receives only original transaction bytes."}))

    empty = _v5_bytes(branch_id=branch, lock_time=0x10203040, expiry_height=0xA1B2C3D4,
                      inputs=[], outputs=[], spends=[], sapling_outputs=[])
    transparent_only = _v5_bytes(branch_id=branch, lock_time=0x01020304, expiry_height=0xA1B2C3D4,
                                 inputs=samples["inputs"][:1], outputs=samples["outputs"][:2], spends=[], sapling_outputs=[])
    spend_only = _v5_bytes(branch_id=branch, lock_time=0x11223344, expiry_height=0x55667788,
                           inputs=[], outputs=[], spends=samples["spends"][:1], sapling_outputs=[], sapling_balance=-37,
                           sapling_anchor=samples["saplingAnchor"], sapling_binding=samples["saplingBinding"])
    output_only = _v5_bytes(branch_id=branch, lock_time=0x99AABBCC, expiry_height=0x01010101,
                            inputs=[], outputs=[], spends=[], sapling_outputs=samples["saplingOutputs"][:1], sapling_balance=0,
                            sapling_binding=samples["saplingBinding"])
    sapling_both = _v5_bytes(branch_id=branch, lock_time=0x22334455, expiry_height=0x66778899,
                             inputs=[], outputs=[], spends=samples["spends"][:1], sapling_outputs=samples["saplingOutputs"][:1],
                             sapling_balance=1, sapling_anchor=samples["saplingAnchor"], sapling_binding=samples["saplingBinding"])
    orchard_only = _v5_bytes(branch_id=branch, lock_time=0xDEADBEEF, expiry_height=0xCAFEBABE,
                             inputs=[], outputs=[], spends=[], sapling_outputs=[], actions=samples["actions"],
                             orchard_flags=samples["orchardFlags"], orchard_balance=-1,
                             orchard_anchor=samples["orchardAnchor"], orchard_proof=samples["orchardProof"],
                             orchard_binding=samples["orchardBinding"])
    combined = _v5_bytes(branch_id=branch, lock_time=0x0A0B0C0D, expiry_height=0x0E0F1011,
                         inputs=samples["inputs"], outputs=samples["outputs"], spends=samples["spends"],
                         sapling_outputs=samples["saplingOutputs"], sapling_balance=-37,
                         sapling_anchor=samples["saplingAnchor"], sapling_binding=samples["saplingBinding"],
                         actions=samples["actions"], orchard_flags=samples["orchardFlags"], orchard_balance=73,
                         orchard_anchor=samples["orchardAnchor"], orchard_proof=samples["orchardProof"],
                         orchard_binding=samples["orchardBinding"])
    output_only_view = parse_v5(output_only, 0, len(output_only))
    if len(empty) != 25:
        _fail("empty V5 source witness is not 25 bytes")

    presence_cases = [
        _case("v5-presence-all-absent", "presence", empty, 0, len(empty), classification="exact",
              provenance=_synthetic_provenance("synthetic-v5-presence", samples, structure="all absent"),
              native={"expectation": "success", "mode": "exact", "transactionHex": empty.hex(),
                      "basis": "Pinned Zebra V5 vector test documents empty V5 deserialization; no admission claim."}),
        _case("v5-presence-transparent-only", "presence", transparent_only, 0, len(transparent_only), classification="exact",
              provenance=_synthetic_provenance("synthetic-v5-presence", samples, structure="transparent only"),
              native={"expectation": "success", "mode": "exact", "transactionHex": transparent_only.hex(),
                      "basis": "Only original transparent records and a known embedded branch are used."}),
        _case("v5-presence-sapling-spend-only", "presence", spend_only, 0, len(spend_only), classification="exact",
              provenance=_synthetic_provenance("synthetic-v5-presence", samples, structure="Sapling spend only"),
              native={"expectation": "success", "mode": "exact", "transactionHex": spend_only.hex(),
                      "basis": "All typed Sapling fields are original reader-observed records."}),
        _case("v5-presence-sapling-output-only-zero-balance", "presence", output_only, 0, len(output_only), classification="exact",
              provenance=_synthetic_provenance("synthetic-v5-presence", samples,
                                               structure="Sapling output only", presentZeroBalance=True),
              native={"expectation": "success", "mode": "exact", "transactionHex": output_only.hex(),
                      "basis": "The present zero balance is serialized despite no Sapling spends."},
              controls=[_mutated_control(
                  output_only_view, "output-only-balance-absent",
                  lambda record: (record["sapling"].__setitem__("valueBalance", None),
                                  record["sapling"].__setitem__("bindingSig", None)))]),
        _case("v5-presence-sapling-both", "presence", sapling_both, 0, len(sapling_both), classification="exact",
              provenance=_synthetic_provenance("synthetic-v5-presence", samples, structure="Sapling spend and output"),
              native={"expectation": "success", "mode": "exact", "transactionHex": sapling_both.hex(),
                      "basis": "All typed Sapling fields are original reader-observed records."}),
        _case("v5-presence-orchard-only", "presence", orchard_only, 0, len(orchard_only), classification="exact",
              provenance=_synthetic_provenance("synthetic-v5-presence", samples, structure="Orchard only"),
              native={"expectation": "success", "mode": "exact", "transactionHex": orchard_only.hex(),
                      "basis": "All Orchard action and tail encodings are original reader-observed records."}),
        _case("v5-presence-all-pools", "presence", combined, 0, len(combined), classification="exact",
              provenance=_synthetic_provenance("synthetic-v5-presence", samples, structure="all pools asymmetric"),
              native={"expectation": "success", "mode": "exact", "transactionHex": combined.hex(),
                      "basis": "All fixed typed records are sampled from pinned accepted-vector transactions."}),
    ]

    combined_view = parse_v5(combined, 0, len(combined))
    swapped_spends = deepcopy(samples["spends"])
    swapped_spends[0]["proof"], swapped_spends[1]["proof"] = swapped_spends[1]["proof"], swapped_spends[0]["proof"]
    proof_swapped = _v5_bytes(branch_id=branch, lock_time=0x0A0B0C0D, expiry_height=0x0E0F1011,
                              inputs=samples["inputs"], outputs=samples["outputs"], spends=swapped_spends,
                              sapling_outputs=samples["saplingOutputs"], sapling_balance=-37,
                              sapling_anchor=samples["saplingAnchor"], sapling_binding=samples["saplingBinding"],
                              actions=samples["actions"], orchard_flags=samples["orchardFlags"], orchard_balance=73,
                              orchard_anchor=samples["orchardAnchor"], orchard_proof=samples["orchardProof"],
                              orchard_binding=samples["orchardBinding"])
    swapped_actions = deepcopy(samples["actions"])
    swapped_actions[0]["spendAuthSig"], swapped_actions[1]["spendAuthSig"] = (
        swapped_actions[1]["spendAuthSig"], swapped_actions[0]["spendAuthSig"])
    signature_swapped = _v5_bytes(branch_id=branch, lock_time=0x0A0B0C0D, expiry_height=0x0E0F1011,
                                  inputs=samples["inputs"], outputs=samples["outputs"], spends=samples["spends"],
                                  sapling_outputs=samples["saplingOutputs"], sapling_balance=-37,
                                  sapling_anchor=samples["saplingAnchor"], sapling_binding=samples["saplingBinding"],
                                  actions=swapped_actions, orchard_flags=samples["orchardFlags"], orchard_balance=73,
                                  orchard_anchor=samples["orchardAnchor"], orchard_proof=samples["orchardProof"],
                                  orchard_binding=samples["orchardBinding"])
    proof_swapped_view = parse_v5(proof_swapped, 0, len(proof_swapped))
    signature_swapped_view = parse_v5(signature_swapped, 0, len(signature_swapped))
    if (proof_swapped_view["sapling"]["spends"][0]["proof"]["wireHex"]
            != combined_view["sapling"]["spends"][1]["proof"]["wireHex"]):
        _fail("Sapling proof order variant did not preserve new source association")
    if (signature_swapped_view["orchard"]["actions"][0]["spendAuthSig"]["wireHex"]
            != combined_view["orchard"]["actions"][1]["spendAuthSig"]["wireHex"]):
        _fail("Orchard signature order variant did not preserve new source association")
    indexing_cases = [
        _case("v5-asymmetric-multi", "indexing", combined, 0, len(combined), classification="exact",
              provenance=_synthetic_provenance(
                  "synthetic-v5-asymmetric", samples,
                  counts={"inputs": 2, "outputs": 1, "spends": 2, "saplingOutputs": 2, "actions": 2}),
              native={"expectation": "success", "mode": "exact", "transactionHex": combined.hex(),
                      "basis": "Every typed component is an original record; cardinalities are intentionally asymmetric."},
              controls=[
                  _mutated_control(
                      combined_view, "embedded-common-word-order",
                      lambda record: record.update({"branchId": record["lockTime"],
                                                     "lockTime": record["expiryHeight"],
                                                     "expiryHeight": record["branchId"]})),
                  _mutated_control(combined_view, "orchard-action-omitted",
                                   lambda record: record["orchard"]["actions"].pop()),
                  {"id": "shared-anchor-repeat", "kind": "layout-disagreement",
                   "record": {"physicalAnchorOccurrences": 2}, "expectedOutcome": "sourceMismatch"},
                  {"id": "spurious-authorization-count", "kind": "layout-disagreement",
                   "record": {"spendProofCountPrefix": True}, "expectedOutcome": "sourceMismatch"},
                  {"id": "v4-style-interleave", "kind": "layout-disagreement",
                   "record": {"saplingOrder": "effect-proof-signature-interleaved"},
                   "expectedOutcome": "sourceMismatch"},
              ]),
        _case("v5-sapling-proof-order-swap", "order-association", proof_swapped, 0, len(proof_swapped),
              classification="exact", provenance=_synthetic_provenance("synthetic-v5-order", samples,
              changedAssociation="Sapling proof source index order swapped; raw grammar remains valid."), native=None,
              controls=[_swapped_association(proof_swapped_view, kind="sapling-proof-index",
                                               left=samples["spends"][0]["proof"], right=samples["spends"][1]["proof"])]),
        _case("v5-orchard-signature-order-swap", "order-association", signature_swapped, 0, len(signature_swapped),
              classification="exact", provenance=_synthetic_provenance("synthetic-v5-order", samples,
              changedAssociation="Orchard action signature source index order swapped; raw grammar remains valid."), native=None,
              controls=[_swapped_association(signature_swapped_view, kind="orchard-signature-index",
                                               left=samples["actions"][0]["spendAuthSig"], right=samples["actions"][1]["spendAuthSig"])]),
    ]

    proof_formula = 2720 + 2272 * len(samples["actions"])
    if len(samples["orchardProof"]) != proof_formula:
        _fail("pinned two-action Orchard proof no longer has the selected canonical formula length")
    proof_below = b""
    proof_above = samples["orchardProof"] + b"\xa5"
    proof_cases = []
    for suffix, proof, phase in (("below-zero", proof_below, "fails"),
                                 ("at-canonical", samples["orchardProof"], "passes"),
                                 ("above", proof_above, "fails")):
        raw = _v5_bytes(branch_id=branch, lock_time=0x13579BDF, expiry_height=0x2468ACE0,
                        inputs=[], outputs=[], spends=[], sapling_outputs=[], actions=samples["actions"],
                        orchard_flags=samples["orchardFlags"], orchard_balance=0,
                        orchard_anchor=samples["orchardAnchor"], orchard_proof=proof,
                        orchard_binding=samples["orchardBinding"])
        controls = []
        if suffix == "below-zero":
            controls = [_mutated_control(
                parse_v5(raw, 0, len(raw)), "orchard-proof-derived-from-actions",
                lambda record: record["orchard"]["proofLength"].__setitem__("value", proof_formula))]
        proof_cases.append(_case(f"v5-orchard-proof-{suffix}", "proof-length", raw, 0, len(raw),
                                 classification="exact", provenance=_synthetic_provenance("raw-v5-proof-length", samples,
                                 canonicalLength=proof_formula, actualLength=len(proof), rawDomainBroaderThanAdmission=True),
                                 native={"expectation": "success", "mode": "exact", "transactionHex": raw.hex(),
                                         "basis": "Locked pre-NU6.2 Orchard allows the actual declared length."},
                                 contextual={"beforeNu62": "vacuous", "fromNu62LengthOnly": phase,
                                             "proofVerification": "not-claimed"}, controls=controls))
        if suffix == "below-zero":
            later = raw[:8] + (0x5437F330).to_bytes(4, "little") + raw[12:]
            proof_cases.append(_case("v5-orchard-proof-nu62-zero", "proof-length", later, 0, len(later),
                                     classification="exact", provenance=_synthetic_provenance(
                                         "raw-v5-proof-length", samples, actualLength=0, canonicalLength=proof_formula),
                                     native={"expectation": "refused",
                                             "basis": "The embedded NU6.2 branch selects Orchard V2 size enforcement.",
                                             "source": "zcash_primitives 0.31.0 transaction/components/orchard.rs:139-152,169-179"},
                                     contextual={"beforeNu62": "vacuous", "fromNu62LengthOnly": "fails",
                                                 "proofVerification": "not-claimed"}))

    unknown_branch = _v5_bytes(branch_id=0xA5A5A5A5, lock_time=0, expiry_height=0xFFFFFFFF,
                               inputs=[], outputs=[], spends=[], sapling_outputs=[])
    reserved_flags = _v5_bytes(branch_id=branch, lock_time=0, expiry_height=1,
                               inputs=[], outputs=[], spends=[], sapling_outputs=[], actions=samples["actions"][:1],
                               orchard_flags=samples["orchardFlags"] | 0x80, orchard_balance=(1 << 63) - 1,
                               orchard_anchor=samples["orchardAnchor"], orchard_proof=samples["orchardProof"][:1],
                               orchard_binding=samples["orchardBinding"])
    sapling_int64_min = _v5_bytes(branch_id=branch, lock_time=0xFFFFFFFF, expiry_height=0,
                                  inputs=[], outputs=[], spends=samples["spends"][:1], sapling_outputs=[],
                                  sapling_balance=-(1 << 63), sapling_anchor=samples["saplingAnchor"],
                                  sapling_binding=samples["saplingBinding"])
    orchard_int64_max = _v5_bytes(branch_id=branch, lock_time=0, expiry_height=0xFFFFFFFF,
                                  inputs=[], outputs=[], spends=[], sapling_outputs=[], actions=samples["actions"][:1],
                                  orchard_flags=samples["orchardFlags"], orchard_balance=(1 << 63) - 1,
                                  orchard_anchor=samples["orchardAnchor"], orchard_proof=samples["orchardProof"][:1],
                                  orchard_binding=samples["orchardBinding"])
    scalar_cases = [
        _case("v5-scalars-unknown-branch", "scalars", unknown_branch, 0, len(unknown_branch), classification="exact",
              provenance=_synthetic_provenance("raw-v5-scalar", samples, unknownBranch=True,
                                               rawDomainBroaderThanTypedReader=True),
              native={"expectation": "refused", "basis": "The original branch word is not a BranchId enum member.",
                      "source": "zcash_primitives 0.31.0 transaction/mod.rs:1152-1166"},
              controls=[
                  _mutated_control(
                      parse_v5(unknown_branch, 0, len(unknown_branch)), "branch-normalized",
                      lambda record: record["branchId"].update({
                          "value": branch, "wireHex": branch.to_bytes(4, "little").hex(),
                      }),
                  ),
              ]),
        _case("v5-scalars-reserved-orchard-flags", "scalars", reserved_flags, 0, len(reserved_flags), classification="exact",
              provenance=_synthetic_provenance("raw-v5-scalar", samples, rawReservedFlags=True,
                                               rawDomainBroaderThanTypedReader=True),
              native={"expectation": "refused",
                      "basis": "Flags::from_byte rejects reserved bits in V5's Orchard pool.",
                      "source": "zcash_primitives 0.31.0 transaction/components/orchard.rs:187-202,310-315"},
              controls=[
                  _mutated_control(
                      parse_v5(reserved_flags, 0, len(reserved_flags)), "reserved-flag-normalized",
                      lambda record: record["orchard"]["flags"].update({
                          "value": record["orchard"]["flags"]["value"] & 0x03,
                          "wireHex": f"{record['orchard']['flags']['value'] & 0x03:02x}",
                      }),
                  ),
              ]),
        _case("v5-scalars-sapling-int64-min", "scalars", sapling_int64_min, 0, len(sapling_int64_min),
              classification="exact", provenance=_synthetic_provenance(
                  "raw-v5-scalar", samples, saplingBalance=-(1 << 63), rawDomainBroaderThanTypedReader=True),
              native={"expectation": "refused", "basis": "The signed source balance exceeds the SDK money domain.",
                      "source": "zcash_primitives 0.31.0 transaction/components/sapling.rs:450-472 and transaction/mod.rs:1082-1087"}),
        _case("v5-scalars-orchard-int64-max", "scalars", orchard_int64_max, 0, len(orchard_int64_max),
              classification="exact", provenance=_synthetic_provenance(
                  "raw-v5-scalar", samples, orchardBalance=(1 << 63) - 1, rawDomainBroaderThanTypedReader=True),
              native={"expectation": "refused", "basis": "The signed source balance exceeds the SDK money domain.",
                      "source": "zcash_primitives 0.31.0 transaction/components/orchard.rs:121-123 and transaction/mod.rs:1082-1087"}),
    ]
    reserved_bit2 = _v5_bytes(branch_id=0x37A5165B, lock_time=0, expiry_height=1,
                             inputs=[], outputs=[], spends=[], sapling_outputs=[], actions=samples["actions"],
                             orchard_flags=0x07, orchard_balance=0, orchard_anchor=samples["orchardAnchor"],
                             orchard_proof=samples["orchardProof"], orchard_binding=samples["orchardBinding"])
    scalar_cases.append(_case("v5-orchard-reserved-bit2-nu63", "scalars", reserved_bit2, 0, len(reserved_bit2),
                              classification="exact", provenance=_synthetic_provenance(
                                  "raw-v5-reserved-bit2", samples, v5DespiteNu63Branch=True),
                              native={"expectation": "refused", "basis": "The V5 Orchard pool still reserves bit 2.",
                                      "source": "zcash_primitives 0.31.0 transaction/components/orchard.rs:187-202,310-315"}))
    disabled_spends = _v5_bytes(branch_id=branch, lock_time=0, expiry_height=1,
                               inputs=[], outputs=[], spends=[], sapling_outputs=[], actions=samples["actions"],
                               orchard_flags=2, orchard_balance=0, orchard_anchor=samples["orchardAnchor"],
                               orchard_proof=samples["orchardProof"], orchard_binding=samples["orchardBinding"])
    scalar_cases.append(_case(
        "v5-orchard-disabled-spends-retain-actions", "scalars", disabled_spends, 0, len(disabled_spends),
        classification="exact", provenance=_synthetic_provenance("raw-v5-disabled-spends", samples),
        controls=[_mutated_control(
            parse_v5(disabled_spends, 0, len(disabled_spends)), "disabled-action-omitted",
            lambda record: record["nativeProjection"]["orchard"]["actions"].clear())]))

    embedded = b"\x91\x92\x93\x94\x95\x96\x97" + combined + b"\xe1\xe2\xe3\xe4\xe5"
    trailing = combined + b"\x7a\x7b\x7c"
    framing_cases = [
        _case("v5-nonzero-start-bounded-prefix", "trailing", embedded, 7, 7 + len(combined), classification="prefix",
              provenance=_synthetic_provenance("bounded-v5-source", samples, outsideIntervalReplaced=True),
              native={"expectation": "success", "mode": "exact", "transactionHex": combined.hex(),
                      "basis": "The bounded interval in the original backing contains one complete transaction."}),
        _case("v5-same-source-replaced-surroundings", "trailing", b"\x7e"*7 + combined + b"\x89"*8,
              7, 7 + len(combined), classification="prefix",
              provenance=_synthetic_provenance("bounded-v5-source", samples, outsideIntervalReplaced=True)),
        _case("v5-prefix-preserves-selected-trailing", "trailing", trailing, 0, len(trailing), classification="trailing",
              provenance=_synthetic_provenance("bounded-v5-source", samples, trailingHex="7a7b7c"),
              native={"expectation": "success", "mode": "prefix", "transactionHex": combined.hex(),
                      "basis": "The production reader stops before the original suffix."}),
    ]

    # Exact V5 envelope and explicit non-V5 selection fixtures.  They are literals
    # for the shared dispatcher; this raw reader refuses the latter two by design.
    dispatch_cases = [
        _negative("v5-dispatch-wrong-group", "dispatch",
                  V5_VERSION_WORD.to_bytes(4, "little") + (0xDEADBEEF).to_bytes(4, "little"), 0, 8,
                  expected_error="V5 parser was supplied a non-V5 version group ID",
                  provenance={"kind": "literal-envelope", "selection": "wrong-v5-group"}),
        _negative("v5-dispatch-crossed-v4-group", "dispatch",
                  V5_VERSION_WORD.to_bytes(4, "little") + V4_GROUP_ID.to_bytes(4, "little"), 0, 8,
                  expected_error="V5 parser was supplied a non-V5 version group ID",
                  provenance={"kind": "literal-envelope", "selection": "crossed-v4-group"}),
        _negative("v5-dispatch-truncated-envelope", "dispatch", V5_VERSION_WORD.to_bytes(4, "little"), 0, 4,
                  expected_error="truncated V5 version group ID",
                  provenance={"kind": "literal-envelope", "selection": "truncated-v5-envelope"}),
        _negative("v5-dispatch-selected-truncated-body", "dispatch",
                  V5_VERSION_WORD.to_bytes(4, "little") + V5_GROUP_ID.to_bytes(4, "little") + branch.to_bytes(4, "little"),
                  0, 12, expected_error="truncated V5 lock time",
                  provenance={"kind": "literal-envelope", "selection": "selected-v5-truncated-body"}),
        _negative("v5-dispatch-unflagged-raw-5-effective-v2", "dispatch", _effective_v2_empty(5, 0), 0, 11,
                  expected_error="V5 parser was supplied a non-V5 version word",
                  provenance={"kind": "literal-envelope", "dispatchExpected": "effective-v2"}),
        _negative("v5-dispatch-unsupported-v6", "dispatch",
                  V6_VERSION_WORD.to_bytes(4, "little") + V6_GROUP_ID.to_bytes(4, "little"), 0, 8,
                  expected_error="V5 parser was supplied a non-V5 version word",
                  provenance={"kind": "literal-envelope", "dispatchExpected": "unsupported-v6"}),
    ]

    huge_count = (V5_VERSION_WORD.to_bytes(4, "little") + V5_GROUP_ID.to_bytes(4, "little")
                  + branch.to_bytes(4, "little") + (0).to_bytes(4, "little") + (0).to_bytes(4, "little")
                  + b"\xff" + ((1 << 64) - 1).to_bytes(8, "little"))
    nonminimal = empty[:20] + b"\xfd\x00\x00" + empty[21:]
    orchard_zero_proof = _v5_bytes(
        branch_id=branch, lock_time=0, expiry_height=0, inputs=[], outputs=[], spends=[], sapling_outputs=[],
        actions=samples["actions"][:1], orchard_flags=samples["orchardFlags"], orchard_balance=0,
        orchard_anchor=samples["orchardAnchor"], orchard_proof=b"", orchard_binding=samples["orchardBinding"])
    orchard_zero_view = parse_v5(orchard_zero_proof, 0, len(orchard_zero_proof))
    proof_length_start, proof_length_stop = orchard_zero_view["orchard"]["proofLength"]["location"]
    huge_orchard_proof_length = (orchard_zero_proof[:proof_length_start] + b"\xff"
                                 + ((1 << 64) - 1).to_bytes(8, "little")
                                 + orchard_zero_proof[proof_length_stop:])
    nonminimal_orchard_proof_length = (orchard_zero_proof[:proof_length_start] + b"\xfd\x00\x00"
                                       + orchard_zero_proof[proof_length_stop:])
    malformed_cases = [
        _negative("v5-huge-transparent-count-without-data", "compactsize-bounds", huge_count, 0, len(huge_count),
                  expected_error="transparent input count cannot fit the remaining source",
                  provenance={"kind": "literal-impossible-count", "allocation": "none"}),
        _negative("v5-nonminimal-transparent-count", "compactsize-bounds", nonminimal, 0, len(nonminimal),
                  expected_error="noncanonical transparent input count CompactSize",
                  provenance={"kind": "literal-nonminimal-CompactSize"}),
        _negative("v5-huge-orchard-proof-length-without-data", "compactsize-bounds",
                  huge_orchard_proof_length, 0, len(huge_orchard_proof_length),
                  expected_error="truncated Orchard aggregate proof",
                  provenance={"kind": "literal-impossible-proof-length", "allocation": "none"}),
        _negative("v5-nonminimal-orchard-proof-length", "compactsize-bounds",
                  nonminimal_orchard_proof_length, 0, len(nonminimal_orchard_proof_length),
                  expected_error="noncanonical Orchard proof length CompactSize",
                  provenance={"kind": "literal-nonminimal-proof-length"}),
    ]
    count_252 = _v5_bytes(branch_id=branch, lock_time=3, expiry_height=4,
                          inputs=[samples["inputs"][0]] * 252, outputs=[], spends=[], sapling_outputs=[])
    count_253 = _v5_bytes(branch_id=branch, lock_time=3, expiry_height=4,
                          inputs=[samples["inputs"][0]] * 253, outputs=[], spends=[], sapling_outputs=[])
    if parse_v5(count_252, 0, len(count_252))["transparent"]["inputCount"]["wireHex"] != "fc":
        _fail("252-count CompactSize transition changed")
    if parse_v5(count_253, 0, len(count_253))["transparent"]["inputCount"]["wireHex"] != "fdfd00":
        _fail("253-count CompactSize transition changed")
    count_cases = [
        _case("v5-compactsize-input-count-252", "compactsize-bounds", count_252, 0, len(count_252),
              classification="exact", provenance=_synthetic_provenance("raw-v5-CompactSize", samples, count=252), native=None),
        _case("v5-compactsize-input-count-253", "compactsize-bounds", count_253, 0, len(count_253),
              classification="exact", provenance=_synthetic_provenance("raw-v5-CompactSize", samples, count=253), native=None),
    ]
    proof_65535 = _v5_bytes(
        branch_id=branch, lock_time=5, expiry_height=6, inputs=[], outputs=[], spends=[], sapling_outputs=[],
        actions=samples["actions"][:1], orchard_flags=samples["orchardFlags"], orchard_balance=0,
        orchard_anchor=samples["orchardAnchor"], orchard_proof=b"\x55" * 65535,
        orchard_binding=samples["orchardBinding"])
    proof_65536 = _v5_bytes(
        branch_id=branch, lock_time=5, expiry_height=6, inputs=[], outputs=[], spends=[], sapling_outputs=[],
        actions=samples["actions"][:1], orchard_flags=samples["orchardFlags"], orchard_balance=0,
        orchard_anchor=samples["orchardAnchor"], orchard_proof=b"\x56" * 65536,
        orchard_binding=samples["orchardBinding"])
    if parse_v5(proof_65535, 0, len(proof_65535))["orchard"]["proofLength"]["wireHex"] != "fdffff":
        _fail("65535-byte Orchard proof CompactSize transition changed")
    if parse_v5(proof_65536, 0, len(proof_65536))["orchard"]["proofLength"]["wireHex"] != "fe00000100":
        _fail("65536-byte Orchard proof CompactSize transition changed")
    proof_width_cases = [
        _case("v5-orchard-proof-length-65535", "compactsize-bounds", proof_65535, 0, len(proof_65535),
              classification="exact", provenance=_synthetic_provenance(
                  "raw-v5-proof-width", samples, proofBytes=65535, branchId=branch,
                  rawDomainBroaderThanAdmission=True), native=None,
              contextual={"beforeNu62": "vacuous", "fromNu62LengthOnly": "fails",
                          "proofVerification": "not-claimed"}),
        _case("v5-orchard-proof-length-65536", "compactsize-bounds", proof_65536, 0, len(proof_65536),
              classification="exact", provenance=_synthetic_provenance(
                  "raw-v5-proof-width", samples, proofBytes=65536, branchId=branch,
                  rawDomainBroaderThanAdmission=True), native=None,
              contextual={"beforeNu62": "vacuous", "fromNu62LengthOnly": "fails",
                          "proofVerification": "not-claimed"}),
    ]

    budget = {"inputs": 2, "outputs": 1, "spends": 2, "saplingOutputs": 2,
              "actions": 2, "orchardProofBytes": proof_formula}
    budget_cases = [
        _budget_case("v5-budget-source-fitting", combined, budget, outcome="accepted",
                     provenance=_synthetic_provenance("raw-v5-budget", samples, scope="source-fitting explicit budget")),
        _budget_case("v5-budget-orchard-proof-insufficient", combined, {**budget, "orchardProofBytes": proof_formula - 1},
                     outcome="resource-refused",
                     provenance=_synthetic_provenance("raw-v5-budget", samples,
                                                      scope="explicit operational refusal, not raw consensus invalidity")),
    ]

    # A V4-style parser interleaves each Sapling effect with its proof and signature.
    # The unchanged V5 literal above is its independent negative control: its source
    # order has both effect vectors before all proof/signature arrays.

    minimal_v5_first = _v5_bytes(branch_id=branch, lock_time=7, expiry_height=0,
                                  inputs=[], outputs=[], spends=[], sapling_outputs=[])
    minimal_v5_second = _v5_bytes(branch_id=branch, lock_time=8, expiry_height=0,
                                   inputs=[], outputs=[], spends=[], sapling_outputs=[])
    if len(minimal_v5_first) != 25 or len(minimal_v5_second) != 25:
        _fail("minimal multiple-V5 scalar witnesses are not 25 bytes")
    mixed_cases = [
        _mixed_case("v5-mixed-v5-first", main["header"], [combined, _legacy_v1_empty(1), _effective_v2_empty(5, 2)], 0,
                    _synthetic_provenance("synthetic-mixed-block", samples, legacyAliases=[1, 5])),
        _mixed_case("v5-mixed-v5-middle", main["header"], [_legacy_v1_empty(1), combined, _effective_v2_empty(5, 2)], 1,
                    _synthetic_provenance("synthetic-mixed-block", samples, legacyAliases=[1, 5])),
        _mixed_case("v5-mixed-v5-last", main["header"], [_legacy_v1_empty(1), _effective_v2_empty(5, 2), combined], 2,
                    _synthetic_provenance("synthetic-mixed-block", samples, legacyAliases=[1, 5])),
        _mixed_case("v5-mixed-v4-v5-effective-v2", main["header"],
                    [_v4_empty(0x01020304, 0x05060708), combined, _effective_v2_empty(5, 2)], 1,
                    _synthetic_provenance("synthetic-mixed-block", samples, legacyAliases=[5], includesV4=True)),
        _mixed_case("v5-mixed-two-empty-v5-distinct-scalars", main["header"],
                    [minimal_v5_first, minimal_v5_second], 0,
                    _synthetic_provenance("synthetic-mixed-block", samples,
                                          scenario="minimal-two-empty-v5-distinct-scalars",
                                          v5LockTimes=[7, 8], v5OccurrenceCount=2),
                    comparison_controls=True),
        _mixed_case("v5-mixed-v1-effective-v2-v3-v4-two-v5", main["header"], [
                    _legacy_v1_empty(1), _effective_v2_empty(5, 2), _v3_empty(3, 4), combined,
                    _v4_empty(0x01020304, 0x05060708), orchard_only], 3,
                    _synthetic_provenance("synthetic-mixed-block", samples,
                                          scenario="rich-v3-neighbor-distinct-v5-shapes",
                                          legacyAliases=[1, 5], includesV3=True, includesV4=True,
                                          v5BundleShapes=["transparent-sapling-orchard", "orchard-only"],
                                          v5OccurrenceCount=2)),
    ]

    rows = [*original_cases, *presence_cases, *indexing_cases, *proof_cases, *scalar_cases, *framing_cases,
            *dispatch_cases, *malformed_cases, *count_cases, *proof_width_cases, *budget_cases,
            *_truncations(combined, _synthetic_provenance("raw-v5-truncation", samples)), *mixed_cases]
    _validate_cases(rows)
    return rows


def input_identities(root: Path) -> list[Json]:
    """Bind the exact independent fixtures and pinned primitive dependency closure inputs."""
    from observations import identity

    lock_path = root / "Cargo.lock"
    lock_text = lock_path.read_text(encoding="utf-8")
    primitive_marker = f'name = "zcash_primitives"\nversion = "{ZCASH_PRIMITIVES_VERSION}"'
    if primitive_marker not in lock_text:
        _fail("Cargo.lock no longer selects the pinned zcash_primitives version")
    paths = [lock_path, root / "vendor/zebra/Cargo.lock", *(root / path for path in _ORIGINAL_ANCHORS)]
    identities = [identity(path) for path in paths]
    if not any(item["path"].endswith("Cargo.lock") and item["sha256"] for item in identities):
        _fail("V5 fixture input identity lacks Cargo.lock")
    return identities
