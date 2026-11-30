"""Independent V4/Sapling byte expectations for the historical component.

This is a direct source-layout parser.  It does not call a Lean codec, native
serializer, or expected offsets to discover transaction boundaries.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import json
from pathlib import Path

from sprout_cases import (
    AUTHORIZATION_BYTES,
    HEADER_FIXED_BYTES,
    JOIN_SPLIT_BYTES,
    Json,
    NATIVE_PIN,
    V3_GROUP_ID,
    V3_RAW_WORD,
    _amount_field,
    _compact,
    _digest_domain,
    _hash_field,
    _parse_input,
    _parse_joinsplit,
    _parse_output,
    _read_compact,
    _sha256d_display,
    _span,
    _take,
    _uint32_field,
    _v2_joinsplits,
)


V4_RAW_WORD = 0x80000004
V4_GROUP_ID = 0x892F2085
SAPLING_SPEND_BYTES = 384
SAPLING_OUTPUT_BYTES = 948
GROTH16_JOINSPLIT_BYTES = 1698
GROTH16_PROOF_BYTES = 192
BINDING_SIGNATURE_BYTES = 64
V4_419200 = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-419-200.txt")
V4_419201 = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-419-201.txt")
V4_419202 = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-419-202.txt")
ZEBRA_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"
PROFILE = Path("profiles/zcash-historical-mainnet-v2.json")


def _fail(detail: str) -> None:
    raise ValueError(f"V4 fixture: {detail}")


def _bytes_field(value: bytes) -> Json:
    return {"wireHex": value.hex(), "bytes": len(value)}


def _parse_spend(raw: bytes, start: int, index: int) -> tuple[Json, Json, int, Json]:
    wire, stop = _take(raw, start, SAPLING_SPEND_BYTES, "Sapling V4 spend")
    fields = {
        "cv": _span(start, start + 32),
        "anchor": _span(start + 32, start + 64),
        "nullifier": _span(start + 64, start + 96),
        "rk": _span(start + 96, start + 128),
        "proof": _span(start + 128, start + 320),
        "spendAuthSig": _span(start + 320, stop),
    }
    record = {
        "index": index,
        "wireHex": wire.hex(),
        "wireSize": SAPLING_SPEND_BYTES,
        "cv": _hash_field(wire[0:32]),
        "anchor": _hash_field(wire[32:64]),
        "nullifier": _hash_field(wire[64:96]),
        "rk": _hash_field(wire[96:128]),
        "proof": _bytes_field(wire[128:320]),
        "spendAuthSig": _bytes_field(wire[320:384]),
    }
    projection = {"anchor": record["anchor"]["displayHex"], "nullifier": record["nullifier"]["displayHex"]}
    return record, projection, stop, fields


def _parse_output_description(raw: bytes, start: int, index: int) -> tuple[Json, str, int, Json]:
    wire, stop = _take(raw, start, SAPLING_OUTPUT_BYTES, "Sapling V4 output")
    fields = {
        "cv": _span(start, start + 32),
        "cmu": _span(start + 32, start + 64),
        "ephemeralKey": _span(start + 64, start + 96),
        "encryptedCiphertext": _span(start + 96, start + 676),
        "outCiphertext": _span(start + 676, start + 756),
        "proof": _span(start + 756, stop),
    }
    record = {
        "index": index,
        "wireHex": wire.hex(),
        "wireSize": SAPLING_OUTPUT_BYTES,
        "cv": _hash_field(wire[0:32]),
        "cmu": _hash_field(wire[32:64]),
        "ephemeralKey": _hash_field(wire[64:96]),
        "encryptedCiphertext": _bytes_field(wire[96:676]),
        "outCiphertext": _bytes_field(wire[676:756]),
        "proof": _bytes_field(wire[756:948]),
    }
    return record, record["cmu"]["displayHex"], stop, fields


def _parse_groth16_joinsplit(raw: bytes, start: int, index: int) -> tuple[Json, Json, int, Json]:
    wire, stop = _take(raw, start, GROTH16_JOINSPLIT_BYTES, "Groth16 Sprout JoinSplit")
    fields = {
        "vpubOld": _span(start, start + 8),
        "vpubNew": _span(start + 8, start + 16),
        "anchor": _span(start + 16, start + 48),
        "nullifiers": [_span(start + 48, start + 80), _span(start + 80, start + 112)],
        "commitments": [_span(start + 112, start + 144), _span(start + 144, start + 176)],
        "ephemeralKey": _span(start + 176, start + 208),
        "randomSeed": _span(start + 208, start + 240),
        "macs": [_span(start + 240, start + 272), _span(start + 272, start + 304)],
        "proof": _span(start + 304, start + 496),
        "ciphertexts": [_span(start + 496, start + 1097), _span(start + 1097, stop)],
    }
    record = {
        "index": index,
        "wireHex": wire.hex(),
        "wireSize": GROTH16_JOINSPLIT_BYTES,
        "vpubOld": _amount_field(wire[0:8]),
        "vpubNew": _amount_field(wire[8:16]),
        "anchor": _hash_field(wire[16:48]),
        "nullifiers": [_hash_field(wire[48:80]), _hash_field(wire[80:112])],
        "commitments": [_hash_field(wire[112:144]), _hash_field(wire[144:176])],
        "ephemeralKey": _hash_field(wire[176:208]),
        "randomSeed": _hash_field(wire[208:240]),
        "macs": [_hash_field(wire[240:272]), _hash_field(wire[272:304])],
        "proof": _bytes_field(wire[304:496]),
        "ciphertexts": [_bytes_field(wire[496:1097]), _bytes_field(wire[1097:1698])],
    }
    projection = {
        "vpubOld": record["vpubOld"]["nativeCAmount"],
        "vpubNew": record["vpubNew"]["nativeCAmount"],
        "anchor": record["anchor"]["displayHex"],
        "nullifiers": [field["displayHex"] for field in record["nullifiers"]],
        "commitments": [field["displayHex"] for field in record["commitments"]],
    }
    return record, projection, stop, fields


def _parse_v4_transaction(raw: bytes, start: int) -> Json:
    transaction_start = start
    version_wire, start = _take(raw, start, 4, "V4 transaction version")
    raw_word = int.from_bytes(version_wire, "little")
    if raw_word != V4_RAW_WORD:
        _fail("V4 parser was supplied a non-V4 version word")
    group_start = start
    group_wire, start = _take(raw, start, 4, "V4 version group ID")
    group_id = int.from_bytes(group_wire, "little")
    if group_id != V4_GROUP_ID:
        _fail("V4 parser was supplied a non-Sapling group ID")

    input_count, start = _read_compact(raw, start)
    inputs, input_spans = [], []
    for _ in range(input_count):
        item, start, script_span = _parse_input(raw, start)
        inputs.append(item)
        input_spans.append(script_span)
    output_count, start = _read_compact(raw, start)
    outputs, output_spans = [], []
    for _ in range(output_count):
        item, start, script_span = _parse_output(raw, start)
        outputs.append(item)
        output_spans.append(script_span)

    lock_start = start
    lock_wire, start = _take(raw, start, 4, "V4 lock time")
    lock_time = int.from_bytes(lock_wire, "little")
    expiry_start = start
    expiry_wire, start = _take(raw, start, 4, "V4 expiry height")
    expiry_height = int.from_bytes(expiry_wire, "little")
    balance_start = start
    balance_wire, start = _take(raw, start, 8, "V4 Sapling balance")
    balance = int.from_bytes(balance_wire, "little", signed=True)

    spend_count, start = _read_compact(raw, start)
    spends, projected_spends, spend_spans = [], [], []
    for index in range(spend_count):
        item_start = start
        item, projected, start, fields = _parse_spend(raw, start, index)
        spends.append(item)
        projected_spends.append(projected)
        spend_spans.append({"span": _span(item_start, start), "fields": fields})

    sapling_output_count, start = _read_compact(raw, start)
    sapling_outputs, commitments, sapling_output_spans = [], [], []
    for index in range(sapling_output_count):
        item_start = start
        item, commitment, start, fields = _parse_output_description(raw, start, index)
        sapling_outputs.append(item)
        commitments.append(commitment)
        sapling_output_spans.append({"span": _span(item_start, start), "fields": fields})

    joinsplit_count, start = _read_compact(raw, start)
    joinsplits, projected_joinsplits, joinsplit_spans = [], [], []
    for index in range(joinsplit_count):
        item_start = start
        item, projected, start, fields = _parse_groth16_joinsplit(raw, start, index)
        joinsplits.append(item)
        projected_joinsplits.append(projected)
        joinsplit_spans.append({"span": _span(item_start, start), "fields": fields})

    authorization_span = None
    if joinsplit_count:
        tail_start = start
        public_key, start = _take(raw, start, 32, "V4 JoinSplit public key")
        signature, start = _take(raw, start, 64, "V4 JoinSplit signature")
        authorization = {"present": True, "publicKey": _hash_field(public_key), "signatureWireHex": signature.hex()}
        authorization_span = _span(tail_start, start)
    else:
        authorization = {"present": False, "publicKey": None, "signatureWireHex": None}

    binding_span = None
    if spend_count or sapling_output_count:
        binding_start = start
        binding, start = _take(raw, start, BINDING_SIGNATURE_BYTES, "V4 Sapling binding signature")
        binding_signature: str | None = binding.hex()
        binding_span = _span(binding_start, start)
    else:
        binding_signature = None

    transaction = raw[transaction_start:start]
    txid = _sha256d_display(transaction)
    projection = {
        "hash": txid,
        "version": 4,
        "overwintered": True,
        "versionGroupId": V4_GROUP_ID,
        "expiryHeight": expiry_height,
        "saplingBalance": balance,
        "rawSize": len(transaction),
        "lockTime": lock_time,
        "inputs": inputs,
        "outputs": outputs,
        "joinSplits": projected_joinsplits,
        "saplingSpends": projected_spends,
        "saplingCommitments": commitments,
    }
    raw_sapling = {
        "version": {"rawWord": raw_word, "rawWordWireHex": version_wire.hex(),
                    "unflaggedVersion": 4, "overwintered": True},
        "groupId": _uint32_field(group_id, group_wire),
        "expiryHeight": _uint32_field(expiry_height, expiry_wire),
        "lockTime": _uint32_field(lock_time, lock_wire),
        "saplingBalance": balance,
        "balanceBytes": balance_wire.hex(),
        "transparentInputsCount": input_count,
        "transparentOutputsCount": output_count,
        "spends": spends,
        "outputs": sapling_outputs,
        "joinSplits": joinsplits,
        "authorization": authorization,
        "bindingSig": binding_signature,
        "serialized": {"rawHex": transaction.hex(), "rawSize": len(transaction), "transactionHashDisplay": txid},
        "rawSize": len(transaction),
    }
    spans = {
        "groupSpan": _span(group_start, group_start + 4),
        "inputSpans": input_spans,
        "outputSpans": output_spans,
        "lockSpan": _span(lock_start, lock_start + 4),
        "expirySpan": _span(expiry_start, expiry_start + 4),
        "balanceSpan": _span(balance_start, balance_start + 8),
        "spendSpans": spend_spans,
        "saplingOutputSpans": sapling_output_spans,
        "joinSplitSpans": joinsplit_spans,
        "authorizationSpan": authorization_span,
        "bindingSigSpan": binding_span,
    }
    return {"start": transaction_start, "stop": start, "projection": projection,
            "rawSapling": raw_sapling, "spans": spans}


def _parse_old_transaction(raw: bytes, start: int) -> Json:
    """Parse V1/effective-V2/V3 only for synthetic mixed-union fixture framing."""
    transaction_start = start
    version_wire, start = _take(raw, start, 4, "old transaction version")
    raw_word = int.from_bytes(version_wire, "little")
    overwintered = bool(raw_word >> 31)
    version = raw_word & 0x7FFFFFFF
    group_id, group_wire = 0, b""
    if overwintered:
        group_wire, start = _take(raw, start, 4, "old version group ID")
        group_id = int.from_bytes(group_wire, "little")
        if (version, group_id) != (3, V3_GROUP_ID):
            _fail("synthetic mixed fixture contains unsupported flagged old transaction")
    if not overwintered and version == 0:
        _fail("synthetic mixed fixture contains raw version zero")
    input_count, start = _read_compact(raw, start)
    inputs = []
    for _ in range(input_count):
        item, start, _ = _parse_input(raw, start)
        inputs.append(item)
    output_count, start = _read_compact(raw, start)
    outputs = []
    for _ in range(output_count):
        item, start, _ = _parse_output(raw, start)
        outputs.append(item)
    lock_wire, start = _take(raw, start, 4, "old lock time")
    lock_time = int.from_bytes(lock_wire, "little")
    expiry_height = 0
    if overwintered:
        expiry_wire, start = _take(raw, start, 4, "V3 expiry height")
        expiry_height = int.from_bytes(expiry_wire, "little")
    projected_joinsplits = []
    if version >= 2:
        joinsplit_count, start = _read_compact(raw, start)
        for index in range(joinsplit_count):
            item, projected, start, _ = _parse_joinsplit(raw, start, index)
            projected_joinsplits.append(projected)
        if joinsplit_count:
            _, start = _take(raw, start, AUTHORIZATION_BYTES, "old JoinSplit authorization")
    transaction = raw[transaction_start:start]
    return {"start": transaction_start, "stop": start, "projection": {
        "hash": _sha256d_display(transaction), "version": version, "overwintered": overwintered,
        "versionGroupId": group_id, "expiryHeight": expiry_height, "saplingBalance": 0,
        "rawSize": len(transaction), "lockTime": lock_time, "inputs": inputs, "outputs": outputs,
        "joinSplits": projected_joinsplits, "saplingSpends": [], "saplingCommitments": [],
    }, "rawSapling": None, "spans": {}}


def parse_block(raw: bytes) -> Json:
    if len(raw) < HEADER_FIXED_BYTES:
        _fail("truncated block header")
    solution_size, solution_start = _read_compact(raw, HEADER_FIXED_BYTES)
    header_stop = solution_start + solution_size
    if header_stop > len(raw):
        _fail("truncated Equihash solution")
    transaction_count, transaction_start = _read_compact(raw, header_stop)
    transactions = []
    offset = transaction_start
    for _ in range(transaction_count):
        if offset + 4 > len(raw):
            _fail("truncated transaction version")
        raw_word = int.from_bytes(raw[offset:offset + 4], "little")
        transaction = _parse_v4_transaction(raw, offset) if raw_word == V4_RAW_WORD else _parse_old_transaction(raw, offset)
        transactions.append(transaction)
        offset = transaction["stop"]
    if offset != len(raw):
        _fail("trailing block bytes")
    header = raw[:header_stop]
    projection = {
        "rawSha256": hashlib.sha256(raw).hexdigest(),
        "hash": _sha256d_display(header),
        "parentHash": raw[4:36][::-1].hex(),
        "version": int.from_bytes(raw[0:4], "little", signed=True),
        "time": int.from_bytes(raw[100:104], "little"),
        "nBits": int.from_bytes(raw[104:108], "little"),
        "merkleRoot": raw[36:68][::-1].hex(),
        "commitment": raw[68:100][::-1].hex(),
        "rawSize": len(raw),
        "transactions": [item["projection"] for item in transactions],
    }
    return {"raw": raw, "headerStop": header_stop, "transactionCountStop": transaction_start,
            "transactions": transactions, "projection": projection}


def _block_from_transactions(header: bytes, transactions: list[bytes]) -> bytes:
    return header + _compact(len(transactions)) + b"".join(transactions)


def _v1_empty(lock_time: int = 0) -> bytes:
    return (1).to_bytes(4, "little") + _compact(0) + _compact(0) + lock_time.to_bytes(4, "little")


def _v3_joinsplits(lock_time: int, expiry_height: int, joinsplits: list[bytes], authorization: bytes) -> bytes:
    if not 0 <= lock_time <= 0xFFFFFFFF or not 0 <= expiry_height <= 0xFFFFFFFF:
        _fail("V3 UInt32 field outside range")
    if any(len(item) != JOIN_SPLIT_BYTES for item in joinsplits) or len(authorization) != AUTHORIZATION_BYTES:
        _fail("synthetic V3 JoinSplit or authorization width differs")
    return (V3_RAW_WORD.to_bytes(4, "little") + V3_GROUP_ID.to_bytes(4, "little") + _compact(0) + _compact(0)
            + lock_time.to_bytes(4, "little") + expiry_height.to_bytes(4, "little") + _compact(len(joinsplits))
            + b"".join(joinsplits) + authorization)


def _v4_transaction(*, lock_time: int, expiry_height: int, balance: int, spends: list[bytes], outputs: list[bytes],
                    joinsplits: list[bytes], authorization: bytes | None, binding_signature: bytes | None) -> bytes:
    if not 0 <= lock_time <= 0xFFFFFFFF or not 0 <= expiry_height <= 0xFFFFFFFF:
        _fail("V4 UInt32 field outside range")
    if not -(1 << 63) <= balance < (1 << 63):
        _fail("V4 signed balance lies outside i64")
    if any(len(item) != SAPLING_SPEND_BYTES for item in spends):
        _fail("synthetic Sapling spend width differs")
    if any(len(item) != SAPLING_OUTPUT_BYTES for item in outputs):
        _fail("synthetic Sapling output width differs")
    if any(len(item) != GROTH16_JOINSPLIT_BYTES for item in joinsplits):
        _fail("synthetic Groth16 JoinSplit width differs")
    if bool(joinsplits) != (authorization is not None):
        _fail("synthetic JoinSplit authorization has the wrong presence condition")
    if authorization is not None and len(authorization) != AUTHORIZATION_BYTES:
        _fail("synthetic JoinSplit authorization width differs")
    if bool(spends or outputs) != (binding_signature is not None):
        _fail("synthetic binding signature has the wrong presence condition")
    if binding_signature is not None and len(binding_signature) != BINDING_SIGNATURE_BYTES:
        _fail("synthetic binding signature width differs")
    return (V4_RAW_WORD.to_bytes(4, "little") + V4_GROUP_ID.to_bytes(4, "little") + _compact(0) + _compact(0)
            + lock_time.to_bytes(4, "little") + expiry_height.to_bytes(4, "little")
            + balance.to_bytes(8, "little", signed=True) + _compact(len(spends)) + b"".join(spends)
            + _compact(len(outputs)) + b"".join(outputs) + _compact(len(joinsplits)) + b"".join(joinsplits)
            + (authorization or b"") + (binding_signature or b""))


def _wire(record: Json) -> bytes:
    return bytes.fromhex(record["wireHex"])


def _authorization(raw_sapling: Json) -> bytes:
    authorization = raw_sapling["authorization"]
    if not authorization["present"]:
        _fail("positive source JoinSplit lacks authorization")
    public_key = authorization["publicKey"]
    if public_key is None:
        _fail("positive source JoinSplit authorization lacks public key")
    signature = authorization["signatureWireHex"]
    if signature is None:
        _fail("positive source JoinSplit authorization lacks signature")
    return bytes.fromhex(public_key["wireHex"] + signature)


def _binding(raw_sapling: Json) -> bytes:
    binding = raw_sapling["bindingSig"]
    if binding is None:
        _fail("positive source Sapling transaction lacks binding signature")
    return bytes.fromhex(binding)


def _distinct(wire: bytes, offsets: tuple[int, ...], tag: int) -> bytes:
    changed = bytearray(wire)
    for number, offset in enumerate(offsets):
        changed[offset] ^= (tag + number) & 0xFF or 1
    return bytes(changed)


def _source_record(parent: Json, transaction_index: int, kind: str, index: int) -> Json:
    transaction = parent["parsed"]["transactions"][transaction_index]
    raw_sapling = transaction["rawSapling"]
    if raw_sapling is None:
        _fail("source transaction is not V4")
    records = raw_sapling[{"spend": "spends", "output": "outputs", "joinsplit": "joinSplits"}[kind]]
    if index >= len(records):
        _fail(f"source transaction lacks {kind} index {index}")
    wire = _wire(records[index])
    return {
        "distribution": parent["provenance"]["distribution"],
        "parentBlock": parent["provenance"]["parentBlock"],
        "transactionIndex": transaction_index,
        "transactionSpan": _span(transaction["start"], transaction["stop"]),
        "transactionSha256": hashlib.sha256(parent["raw"][transaction["start"]:transaction["stop"]]).hexdigest(),
        f"{kind}Index": index,
        f"{kind}WireSha256": hashlib.sha256(wire).hexdigest(),
        "extraction": "Independent V4 parser selected the original transaction by canonical block count/order before reusing its serialized component.",
    }


def _original(root: Path, path: Path, *, text_sha256: str, raw_sha256: str, decoded_bytes: int,
              transaction_count: int, focus_index: int, focus_span: list[int] | None = None) -> Json:
    encoded = (root / path).read_text(encoding="utf-8")
    raw = bytes.fromhex(encoded)
    parsed = parse_block(raw)
    observed = (hashlib.sha256(encoded.encode()).hexdigest(), hashlib.sha256(raw).hexdigest(), len(raw),
                len(parsed["transactions"]))
    if observed != (text_sha256, raw_sha256, decoded_bytes, transaction_count):
        _fail(f"original {path.name} differs from the pinned independent anchor")
    if any(item["rawSapling"] is None for item in parsed["transactions"]):
        _fail(f"original {path.name} is not entirely tagged V4")
    focus = parsed["transactions"][focus_index]
    if focus_span is not None and _span(focus["start"], focus["stop"]) != focus_span:
        _fail(f"original {path.name} focus extent differs from its independent source anchor")
    return {"raw": raw, "parsed": parsed, "provenance": {
        "kind": "original-zebra-sapling-v4",
        "distribution": {"repository": "https://github.com/ZcashFoundation/zebra", "revision": ZEBRA_PIN,
                         "path": str(path), "textSha256": text_sha256},
        "nativeAuthority": {"sourcePin": NATIVE_PIN, "source": "zcash/zcash"},
        "parentBlock": {"blockHashDisplay": parsed["projection"]["hash"], "rawSha256": raw_sha256,
                        "decodedBytes": decoded_bytes},
        "extraction": "Full original block retained; transaction index and extent are independently parsed from count/order.",
        "expectation": {"transactions": transaction_count, "transactionIndex": focus_index,
                        "span": _span(focus["start"], focus["stop"])},
    }}


def _synthetic(root: Path, first: Json, second: Json, third: Json) -> list[Json]:
    header = first["raw"][:first["parsed"]["headerStop"]]
    sources = [first, second, third]
    source_entries = [
        (parent, tx_index, raw) for parent in sources for tx_index, raw in enumerate(
            item["rawSapling"] for item in parent["parsed"]["transactions"]) if raw is not None
    ]
    spend_entry = next((parent, tx_index, raw) for parent, tx_index, raw in source_entries if raw["spends"])
    output_entry = next((parent, tx_index, raw) for parent, tx_index, raw in source_entries if raw["outputs"])
    joinsplit_entry = next((parent, tx_index, raw) for parent, tx_index, raw in source_entries if raw["joinSplits"])
    spend_parent, spend_tx, spend_raw = spend_entry
    output_parent, output_tx, output_raw = output_entry
    joinsplit_parent, joinsplit_tx, joinsplit_raw = joinsplit_entry
    spend = _wire(spend_raw["spends"][0])
    output = _wire(output_raw["outputs"][0])
    joinsplit = _wire(joinsplit_raw["joinSplits"][0])
    authorization = _authorization(joinsplit_raw)
    binding = _binding(spend_raw if spend_raw["bindingSig"] is not None else output_raw)
    spend_source = _source_record(spend_parent, spend_tx, "spend", 0)
    output_source = _source_record(output_parent, output_tx, "output", 0)
    joinsplit_source = _source_record(joinsplit_parent, joinsplit_tx, "joinsplit", 0)

    other_spend = _distinct(spend, (32, 64, 96), 0x51)
    other_output = _distinct(output, (0, 32, 64, 96, 676), 0x61)
    other_authorization = _distinct(authorization, (0, 32), 0x71)
    other_binding = _distinct(binding, (0, 32), 0x81)
    empty = _v4_transaction(lock_time=0, expiry_height=0, balance=0, spends=[], outputs=[], joinsplits=[],
                            authorization=None, binding_signature=None)
    spend_only = _v4_transaction(lock_time=0x10203040, expiry_height=0xA1B2C3D4, balance=-(1 << 63),
                                 spends=[spend], outputs=[], joinsplits=[], authorization=None, binding_signature=binding)
    output_only = _v4_transaction(lock_time=0x01020304, expiry_height=0xFFFFFFFF, balance=(1 << 63) - 1,
                                  spends=[], outputs=[output], joinsplits=[], authorization=None, binding_signature=binding)
    spend_output = _v4_transaction(lock_time=0x55667788, expiry_height=0x99AABBCC, balance=-1,
                                   spends=[spend], outputs=[output], joinsplits=[], authorization=None,
                                   binding_signature=binding)
    joinsplit_only = _v4_transaction(lock_time=0x0A0B0C0D, expiry_height=0x01010101, balance=1,
                                     spends=[], outputs=[], joinsplits=[joinsplit], authorization=authorization,
                                     binding_signature=None)
    combined = _v4_transaction(lock_time=0x22334455, expiry_height=0x66778899, balance=0,
                               spends=[spend], outputs=[output], joinsplits=[joinsplit], authorization=other_authorization,
                               binding_signature=other_binding)
    multi = _v4_transaction(lock_time=0xCAFEBABE, expiry_height=0xDEADBEEF, balance=-37,
                            spends=[spend, other_spend], outputs=[output, other_output], joinsplits=[joinsplit],
                            authorization=other_authorization, binding_signature=other_binding)
    empty_nonzero = _v4_transaction(lock_time=0xFFFFFFFF, expiry_height=0, balance=73,
                                    spends=[], outputs=[], joinsplits=[], authorization=None, binding_signature=None)
    for name, value, size in [
        ("empty", empty, 29), ("spend", spend_only, 477), ("output", output_only, 1041),
        ("spend-output", spend_output, 1425), ("joinsplit", joinsplit_only, 1823), ("combined", combined, 3219),
    ]:
        if len(value) != size:
            _fail(f"{name} V4 size law differs from its independent literal construction")
    # Reuse an original BCTV14 record solely for the effective-V2/V3 branches of the mixed framing.
    # It is discovered independently from the accepted old parser's fixed data, not supplied by Lean.
    from sprout_cases import parse_block as parse_old_block, _authorization as old_authorization
    old_path = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-501.txt")
    old_raw = bytes.fromhex((root / old_path).read_text(encoding="utf-8"))
    old_parsed = parse_old_block(old_raw, overwinter=True)
    old_sprout = old_parsed["transactions"][2]["rawSprout"]
    if old_sprout is None or not old_sprout["joinSplits"]:
        _fail("pinned V3 source lacks a reusable BCTV14 JoinSplit")
    old_joinsplit = bytes.fromhex(old_sprout["joinSplits"][0]["wireHex"])
    old_auth = old_authorization(old_sprout)
    old_transaction = old_parsed["transactions"][2]
    old_source = {
        "distribution": {"repository": "https://github.com/ZcashFoundation/zebra", "revision": ZEBRA_PIN,
                         "path": str(old_path), "textSha256": "ecaec5f1b5a725793e6a5886eb8be0289842359ad0e9671301ed3cb93e8da655"},
        "parentBlock": {"blockHashDisplay": old_parsed["projection"]["hash"],
                        "rawSha256": "6d25e7be962ba7d882280849ac2ef39b04b0bfac5944231a4a942fc123c54625",
                        "decodedBytes": len(old_raw)},
        "transactionIndex": 2,
        "transactionSpan": _span(old_transaction["start"], old_transaction["stop"]),
        "joinSplitIndex": 0,
        "joinSplitWireSha256": hashlib.sha256(old_joinsplit).hexdigest(),
        "authorizationWireSha256": hashlib.sha256(old_auth).hexdigest(),
        "extraction": "Independent accepted V1-V3 parser selected the original BCTV14 transaction by canonical block count/order.",
    }
    mixed = _block_from_transactions(header, [
        _v1_empty(0x01020304),
        _v2_joinsplits(4, 0x11223344, [old_joinsplit], old_auth),
        _v3_joinsplits(0x55667788, 0x99AABBCC, [old_joinsplit], old_auth),
        combined,
    ])
    shared = {"sourceSpend": spend_source, "sourceOutput": output_source, "sourceJoinSplit": joinsplit_source,
              "proofDisposition": "Native project parsing only; extracted and altered opaque proof/signature bytes are not proof-verification evidence."}
    return [
        {"id": "v4-size-empty-29", "family": "v4-size-structure", "raw": _block_from_transactions(header, [empty]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-size", "structure": "all-vectors-empty", "expectation": "29-byte V4 body"}},
        {"id": "v4-size-spend-477", "family": "v4-size-structure", "raw": _block_from_transactions(header, [spend_only]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-size", "structure": "one-spend", "balance": -(1 << 63), **shared}},
        {"id": "v4-size-output-1041", "family": "v4-size-structure", "raw": _block_from_transactions(header, [output_only]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-size", "structure": "one-output", "balance": (1 << 63) - 1, **shared}},
        {"id": "v4-size-spend-output-1425", "family": "v4-size-structure", "raw": _block_from_transactions(header, [spend_output]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-size", "structure": "one-spend-one-output", "balance": -1, **shared}},
        {"id": "v4-size-joinsplit-1823", "family": "v4-size-structure", "raw": _block_from_transactions(header, [joinsplit_only]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-size", "structure": "one-groth16-joinsplit", "balance": 1, **shared}},
        {"id": "v4-size-combined-3219", "family": "v4-size-structure", "raw": _block_from_transactions(header, [combined]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-size", "structure": "one-spend-output-joinsplit", "distinctAuthorization": True,
                        "distinctBindingSignature": True, **shared}},
        {"id": "v4-asymmetric-multi-components", "family": "v4-asymmetric-multi", "raw": _block_from_transactions(header, [multi]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-asymmetric-multi", "balance": -37, "lockTime": 0xCAFEBABE,
                        "expiryHeight": 0xDEADBEEF, "distinctSpends": True, "distinctOutputs": True,
                        "distinctAuthorization": True, "distinctBindingSignature": True, **shared}},
        {"id": "v4-empty-nonzero-balance", "family": "v4-empty-nonzero-balance", "raw": _block_from_transactions(header, [empty_nonzero]), "focus": 0,
         "provenance": {"kind": "synthetic-v4-empty-nonzero-balance", "balance": 73,
                        "expectation": "Raw V4 preserves signed balance with empty Sapling vectors; later balance admission is deliberately separate."}},
        {"id": "mixed-v1-raw4-v3-v4", "family": "mixed-v1-effective-v2-v3-v4", "raw": mixed, "focus": 3,
        "provenance": {"kind": "synthetic-supported-mixed", "rawVersionWords": [1, 4, V3_RAW_WORD, V4_RAW_WORD],
                       "expectation": "Unflagged raw 4 remains effective-V2/BCTV14 beside exact flagged V4.",
                       "sourceBctv14JoinSplit": old_source, **shared}},
    ]


def _flip_hex(text: str) -> str:
    if not text:
        _fail("cannot mutate an empty hexadecimal field")
    return ("0" if text[0] != "0" else "1") + text[1:]


def _negative_records(expected: Json, post_checks: Json, focus: Json) -> list[Json]:
    tx_index = focus["index"]
    transaction = expected["block"]["transactions"][tx_index]
    raw_position, = [position for position, item in enumerate(expected["rawSaplingTransactions"])
                     if item["txIndex"] == tx_index]
    records: list[Json] = []

    def typed(identifier: str, mutate) -> None:
        candidate = deepcopy(expected["block"])
        mutate(candidate)
        if candidate == expected["block"]:
            _fail(f"{identifier} did not alter the complete block record")
        records.append({"id": identifier, "kind": "full-projection-disagreement", "record": candidate,
                        "expectedOutcome": "nativeMismatch"})

    typed("full-projection-raw-size", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "rawSize", candidate["transactions"][tx_index]["rawSize"] + 1))
    typed("full-projection-sapling-balance", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "saplingBalance", candidate["transactions"][tx_index]["saplingBalance"] ^ 1))
    typed("full-projection-version-group", lambda candidate: candidate["transactions"][tx_index].__setitem__(
        "versionGroupId", candidate["transactions"][tx_index]["versionGroupId"] ^ 1))
    if transaction["lockTime"] != transaction["expiryHeight"]:
        def swap_lock_expiry(candidate: Json) -> None:
            item = candidate["transactions"][tx_index]
            item["lockTime"], item["expiryHeight"] = item["expiryHeight"], item["lockTime"]
        typed("full-projection-lock-expiry-association", swap_lock_expiry)
    if transaction["saplingSpends"]:
        typed("full-projection-spend-nullifier", lambda candidate: candidate["transactions"][tx_index]["saplingSpends"][0].__setitem__(
            "nullifier", _flip_hex(candidate["transactions"][tx_index]["saplingSpends"][0]["nullifier"])))
    if transaction["saplingCommitments"]:
        typed("full-projection-output-commitment", lambda candidate: candidate["transactions"][tx_index]["saplingCommitments"].__setitem__(
            0, _flip_hex(candidate["transactions"][tx_index]["saplingCommitments"][0])))

    def raw(identifier: str, path: tuple[object, ...], mutate) -> None:
        candidate = deepcopy(expected["rawSaplingTransactions"])
        target: object = candidate[raw_position]
        for key in path[:-1]:
            target = target[key]  # type: ignore[index]
        target[path[-1]] = mutate(target[path[-1]])  # type: ignore[index]
        if candidate == expected["rawSaplingTransactions"]:
            _fail(f"{identifier} did not alter the complete raw V4 observation")
        records.append({"id": identifier, "kind": "raw-observation-disagreement", "record": candidate,
                        "expectedOutcome": "nativeMismatch"})

    raw("raw-observation-original-word", ("version", "rawWord"), lambda value: value ^ 1)
    raw("raw-observation-balance-bytes", ("balanceBytes",), _flip_hex)
    raw("raw-observation-serialized-size", ("serialized", "rawSize"), lambda value: value + 1)
    focus_raw = expected["rawSaplingTransactions"][raw_position]
    if focus_raw["spends"]:
        raw("raw-observation-spend-proof", ("spends", 0, "proof", "wireHex"), _flip_hex)
        raw("raw-observation-spend-signature", ("spends", 0, "spendAuthSig", "wireHex"), _flip_hex)
    if focus_raw["outputs"]:
        raw("raw-observation-output-ciphertext", ("outputs", 0, "encryptedCiphertext", "wireHex"), _flip_hex)
        raw("raw-observation-output-proof", ("outputs", 0, "proof", "wireHex"), _flip_hex)
    if focus_raw["joinSplits"]:
        raw("raw-observation-joinsplit-proof", ("joinSplits", 0, "proof", "wireHex"), _flip_hex)
    if focus_raw["bindingSig"] is not None:
        raw("raw-observation-binding-signature", ("bindingSig",), _flip_hex)

    changed_checks = deepcopy(post_checks)
    changed_checks["transaction"]["span"][1] += 1
    records.append({"id": "post-check-transaction-extent", "kind": "post-check-transaction-extent",
                    "record": changed_checks, "expectedOutcome": "postChecksMismatch"})

    def shortened_domain(identifier: str, kind: str, original: Json, *, from_start: bool) -> None:
        altered = deepcopy(original)
        preimage = bytes.fromhex(altered["preimageHex"])
        if len(preimage) < 2:
            _fail(f"{identifier} has no meaningful source range to alter")
        if from_start:
            altered["span"][0] += 1
            preimage = preimage[1:]
        else:
            altered["span"][1] -= 1
            preimage = preimage[:-1]
        altered["preimageHex"] = preimage.hex()
        if altered["algorithm"] == "sha256":
            altered["digest"] = hashlib.sha256(preimage).hexdigest()
        elif altered["algorithm"] == "sha256d-display":
            altered["digest"] = _sha256d_display(preimage)
        else:
            _fail(f"{identifier} has an unknown digest algorithm")
        records.append({"id": identifier, "kind": kind, "record": altered, "expectedOutcome": "digestDomainMismatch"})

    shortened_domain("digest-domain-block", "digest-domain-block", post_checks["digestDomains"]["rawBlock"], from_start=True)
    shortened_domain("digest-domain-header", "digest-domain-header", post_checks["digestDomains"]["header"], from_start=False)
    transaction_digests = deepcopy(post_checks["digestDomains"]["transactions"])
    transaction_digests[tx_index]["preimageHex"] = _flip_hex(transaction_digests[tx_index]["preimageHex"])
    records.append({"id": "digest-domain-transaction", "kind": "digest-domain-transaction", "record": transaction_digests,
                    "expectedOutcome": "digestDomainMismatch"})
    return records


def _case(identifier: str, family: str, raw: bytes, focus_index: int, provenance: Json) -> Json:
    parsed = parse_block(raw)
    if focus_index >= len(parsed["transactions"]):
        _fail(f"{identifier}: focus transaction is outside the block")
    focus = parsed["transactions"][focus_index]
    if focus["rawSapling"] is None:
        _fail(f"{identifier}: focus transaction is not V4")
    raw_sapling = [{**item["rawSapling"], "txIndex": index}
                   for index, item in enumerate(parsed["transactions"]) if item["rawSapling"] is not None]
    expected = {"block": parsed["projection"], "rawSaplingTransactions": raw_sapling}
    transaction_spans = [_span(item["start"], item["stop"]) for item in parsed["transactions"]]
    post_checks = {
        "block": {"headerSpan": _span(0, parsed["headerStop"]),
                  "countSpan": _span(parsed["headerStop"], parsed["transactionCountStop"]),
                  "transactionSpans": transaction_spans},
        "transaction": {"index": focus_index, "span": _span(focus["start"], focus["stop"]), **focus["spans"]},
        "digestDomains": {
            "rawBlock": _digest_domain(raw, _span(0, len(raw)), "sha256"),
            "header": _digest_domain(raw, _span(0, parsed["headerStop"]), "sha256d-display"),
            "transactions": [_digest_domain(raw, span, "sha256d-display") for span in transaction_spans],
        },
    }
    return {"id": identifier, "family": family, "raw": raw, "provenance": provenance,
            "expected": expected, "postChecks": post_checks,
            "negativeRecords": _negative_records(expected, post_checks, {"index": focus_index})}


def cases(root: Path) -> list[Json]:
    first = _original(root, V4_419200,
                      text_sha256="d79feb74ae46a61b34fcda2bd4802a911fce2a593c272e6dd5d236960c2d6ffd",
                      raw_sha256="fb3df01be07541070f084369cba454c469f2eaf78da820af28c4580825bcb4a3",
                      decoded_bytes=1629, transaction_count=1, focus_index=0)
    second = _original(root, V4_419201,
                       text_sha256="e9d7903b20cc62fc701b670c6922ad158efe6739c768444199593757f5852d97",
                       raw_sha256="82b541417299de7064ddbcdfe6ea23a3dd68e79d2f72ada59e7d3462acdd0300",
                       decoded_bytes=33078, transaction_count=10, focus_index=2)
    third = _original(root, V4_419202,
                      text_sha256="37cf8b5735bf849c38df6533b02279717b928446d1f184f9af16c168293660c0",
                      raw_sha256="bbb445f421f8d8102efd66d6564a2ce3db8187d31bcbee8d7f959393cec5685d",
                      decoded_bytes=12590, transaction_count=4, focus_index=3, focus_span=[10217, 12590])
    all_original = [first, second, third]
    totals = (sum(len(parent["parsed"]["transactions"]) for parent in all_original),
              sum(len(tx["rawSapling"]["spends"]) for parent in all_original for tx in parent["parsed"]["transactions"]),
              sum(len(tx["rawSapling"]["outputs"]) for parent in all_original for tx in parent["parsed"]["transactions"]),
              sum(len(tx["rawSapling"]["joinSplits"]) for parent in all_original for tx in parent["parsed"]["transactions"]))
    if totals != (15, 1, 7, 3):
        _fail("original V4 vectors do not retain the required 15/1/7/3 component counts")
    focus = third["parsed"]["transactions"][3]
    if (focus["start"], focus["stop"], len(focus["rawSapling"]["spends"]), len(focus["rawSapling"]["outputs"]),
            focus["rawSapling"]["saplingBalance"], focus["spans"]["bindingSigSpan"]) != (10217, 12590, 1, 2, 10000, [12526, 12590]):
        _fail("block 419202 transaction 3 differs from the required independent V4 coordinate anchor")
    originals = [
        _case("original-sapling-419200", "original-zebra-sapling-v4", first["raw"], 0, first["provenance"]),
        _case("original-sapling-419201", "original-zebra-sapling-v4", second["raw"], 2, second["provenance"]),
        _case("original-sapling-419202", "original-zebra-sapling-v4", third["raw"], 3, third["provenance"]),
    ]
    return [*originals, *(_case(item["id"], item["family"], item["raw"], item["focus"], item["provenance"])
                          for item in _synthetic(root, first, second, third))]


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    if assets is None or archives is None:
        raise FileNotFoundError("V4 component requires --inputs and original --source-archives")
    from observations import identity

    profile_path = root / PROFILE
    profile = json.loads(profile_path.read_bytes())
    phgr, = [source for source in profile["sources"] if source["role"] == "phgr"]
    archive = identity(archives / f"zcash-{phgr['revision']}.tar.gz")
    if archive["sha256"] != phgr["archiveSha256"]:
        _fail("native zcashd source archive pin differs")
    parameters = []
    for parameter in profile["parameters"]:
        pinned = identity(assets / "parameters" / parameter["name"])
        if (pinned["sha256"], pinned["bytes"]) != (parameter["sha256"], parameter["bytes"]):
            _fail(f"parameter pin differs: {parameter['name']}")
        parameters.append(pinned)
    return [identity(profile_path), archive, *parameters, identity(root / V4_419200), identity(root / V4_419201),
            identity(root / V4_419202), identity(root / Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-501.txt"))]
