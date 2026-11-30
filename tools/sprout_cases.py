"""Independent fixture layout for the V1, effective-V2, and V3 Sprout byte gates.

Offsets are discovered from the payload, never from supplied expectations or
by calling the Lean or native codecs. Only the V3 lane enables flagged bodies.
"""
from __future__ import annotations

import hashlib
from typing import Any

HEADER_FIXED_BYTES = 140
JOIN_SPLIT_BYTES = 1802
JOIN_SPLIT_PROOF_OFFSET = 304
JOIN_SPLIT_CIPHERTEXT_OFFSET = 600
CIPHERTEXT_BYTES = 601
AUTHORIZATION_BYTES = 96
V3_RAW_WORD = 0x80000003
V3_GROUP_ID = 0x03C48270
NATIVE_PIN = "0512e9eb00f97172346e0fac854625d59771e4f7"

Json = dict[str, Any]


def _fail(detail: str) -> None:
    raise ValueError(f"Sprout byte fixture: {detail}")


def _sha256d_display(data: bytes) -> str:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()[::-1].hex()


def _compact(value: int) -> bytes:
    if value < 0:
        _fail("negative CompactSize")
    if value < 253:
        return bytes((value,))
    if value <= 0xFFFF:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xFFFFFFFF:
        return b"\xfe" + value.to_bytes(4, "little")
    if value <= 0xFFFFFFFFFFFFFFFF:
        return b"\xff" + value.to_bytes(8, "little")
    _fail("CompactSize exceeds uint64")


def _read_compact(raw: bytes, start: int) -> tuple[int, int]:
    if start >= len(raw):
        _fail("truncated CompactSize")
    lead = raw[start]
    widths = {253: 2, 254: 4, 255: 8}
    if lead < 253:
        return lead, start + 1
    width = widths[lead]
    stop = start + 1 + width
    if stop > len(raw):
        _fail("truncated CompactSize payload")
    value = int.from_bytes(raw[start + 1:stop], "little")
    minimum = {2: 253, 4: 0x10000, 8: 0x100000000}[width]
    if value < minimum:
        _fail("noncanonical CompactSize")
    return value, stop


def _take(raw: bytes, start: int, width: int, label: str) -> tuple[bytes, int]:
    stop = start + width
    if stop > len(raw):
        _fail(f"truncated {label}")
    return raw[start:stop], stop


def _span(start: int, stop: int) -> list[int]:
    return [start, stop]


def _bytes_field(value: bytes) -> Json:
    return {"wireHex": value.hex(), "bytes": len(value)}


def _hash_field(value: bytes) -> Json:
    if len(value) != 32:
        _fail("Hash32 field width differs")
    return {**_bytes_field(value), "displayHex": value[::-1].hex()}


def _amount_field(value: bytes) -> Json:
    if len(value) != 8:
        _fail("CAmount field width differs")
    return {**_bytes_field(value), "sourceUnsigned": int.from_bytes(value, "little"),
            "nativeCAmount": int.from_bytes(value, "little", signed=True)}


def _uint32_field(value: int, wire: bytes) -> Json:
    if len(wire) != 4 or value != int.from_bytes(wire, "little"):
        _fail("UInt32 field and wire disagree")
    return {"value": value, "wireHex": wire.hex()}


def _parse_input(raw: bytes, start: int) -> tuple[Json, int, list[int]]:
    prev_hash, start = _take(raw, start, 32, "transparent previous hash")
    index, start = _take(raw, start, 4, "transparent index")
    script_size, start = _read_compact(raw, start)
    script_start = start
    script, start = _take(raw, start, script_size, "transparent input script")
    sequence, start = _take(raw, start, 4, "transparent input sequence")
    return ({"prevHash": prev_hash[::-1].hex(), "index": int.from_bytes(index, "little"),
             "sequence": int.from_bytes(sequence, "little"), "scriptSig": script.hex()},
            start, _span(script_start, start - 4) if script_size else _span(script_start, script_start))


def _parse_output(raw: bytes, start: int) -> tuple[Json, int, list[int]]:
    value, start = _take(raw, start, 8, "transparent output value")
    script_size, start = _read_compact(raw, start)
    script_start = start
    script, start = _take(raw, start, script_size, "transparent output script")
    return ({"value": int.from_bytes(value, "little", signed=True), "scriptPubKey": script.hex()},
            start, _span(script_start, start))


def _parse_joinsplit(raw: bytes, start: int, index: int) -> tuple[Json, Json, int, Json]:
    wire, stop = _take(raw, start, JOIN_SPLIT_BYTES, "BCTV14 JoinSplit")
    fields = {
        "vpubOld": _span(start, start + 8),
        "vpubNew": _span(start + 8, start + 16),
        "anchor": _span(start + 16, start + 48),
        "nullifiers": [_span(start + 48, start + 80), _span(start + 80, start + 112)],
        "commitments": [_span(start + 112, start + 144), _span(start + 144, start + 176)],
        "ephemeralKey": _span(start + 176, start + 208),
        "randomSeed": _span(start + 208, start + 240),
        "macs": [_span(start + 240, start + 272), _span(start + 272, start + 304)],
        "proof": _span(start + JOIN_SPLIT_PROOF_OFFSET, start + JOIN_SPLIT_CIPHERTEXT_OFFSET),
        "ciphertexts": [_span(start + JOIN_SPLIT_CIPHERTEXT_OFFSET,
                                start + JOIN_SPLIT_CIPHERTEXT_OFFSET + CIPHERTEXT_BYTES),
                        _span(start + JOIN_SPLIT_CIPHERTEXT_OFFSET + CIPHERTEXT_BYTES, stop)],
    }
    raw_record = {
        "index": index,
        "wireHex": wire.hex(),
        "wireSize": JOIN_SPLIT_BYTES,
        "vpubOld": _amount_field(wire[0:8]),
        "vpubNew": _amount_field(wire[8:16]),
        "anchor": _hash_field(wire[16:48]),
        "nullifiers": [_hash_field(wire[48:80]), _hash_field(wire[80:112])],
        "commitments": [_hash_field(wire[112:144]), _hash_field(wire[144:176])],
        "ephemeralKey": _hash_field(wire[176:208]),
        "randomSeed": _hash_field(wire[208:240]),
        "macs": [_hash_field(wire[240:272]), _hash_field(wire[272:304])],
        "proof": _bytes_field(wire[JOIN_SPLIT_PROOF_OFFSET:JOIN_SPLIT_CIPHERTEXT_OFFSET]),
        "ciphertexts": [_bytes_field(wire[JOIN_SPLIT_CIPHERTEXT_OFFSET:
                                            JOIN_SPLIT_CIPHERTEXT_OFFSET + CIPHERTEXT_BYTES]),
                        _bytes_field(wire[JOIN_SPLIT_CIPHERTEXT_OFFSET + CIPHERTEXT_BYTES:])],
    }
    projected = {
        "vpubOld": raw_record["vpubOld"]["nativeCAmount"],
        "vpubNew": raw_record["vpubNew"]["nativeCAmount"],
        "anchor": raw_record["anchor"]["displayHex"],
        "nullifiers": [field["displayHex"] for field in raw_record["nullifiers"]],
        "commitments": [field["displayHex"] for field in raw_record["commitments"]],
    }
    return raw_record, projected, stop, fields


def _parse_transaction(raw: bytes, start: int, *, overwinter: bool) -> Json:
    transaction_start = start
    version_raw, start = _take(raw, start, 4, "transaction version")
    raw_word = int.from_bytes(version_raw, "little")
    overwintered = bool(raw_word >> 31)
    version = raw_word & 0x7FFFFFFF
    group_id = 0
    group_span: list[int] | None = None
    group_wire = b""
    if overwintered:
        if not overwinter:
            _fail("flagged transaction outside legacy scope")
        group_start = start
        group_wire, start = _take(raw, start, 4, "version group ID")
        group_id = int.from_bytes(group_wire, "little")
        group_span = _span(group_start, start)
        if (version, group_id) != (3, V3_GROUP_ID):
            _fail("fixture contains an unsupported flagged transaction")
    elif version == 0:
        _fail("fixture contains unsupported raw version zero")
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
    lock, start = _take(raw, start, 4, "lock time")
    lock_time = int.from_bytes(lock, "little")
    expiry_height = 0
    expiry_span: list[int] | None = None
    expiry_wire = b""
    if overwintered:
        expiry_start = start
        expiry_wire, start = _take(raw, start, 4, "expiry height")
        expiry_height = int.from_bytes(expiry_wire, "little")
        expiry_span = _span(expiry_start, start)
    joinsplits: list[Json] = []
    projected_joinsplits: list[Json] = []
    joinsplit_spans: list[Json] = []
    authorization: Json = {"present": False, "publicKey": None, "signatureWireHex": None}
    authorization_span: list[int] | None = None
    if version >= 2:
        joinsplit_count, start = _read_compact(raw, start)
        for index in range(joinsplit_count):
            item_start = start
            item, projected, start, fields = _parse_joinsplit(raw, start, index)
            joinsplits.append(item)
            projected_joinsplits.append(projected)
            joinsplit_spans.append({"span": _span(item_start, start), "fields": fields})
        if joinsplit_count:
            tail_start = start
            public_key, start = _take(raw, start, 32, "JoinSplit public key")
            signature, start = _take(raw, start, 64, "JoinSplit signature")
            authorization = {"present": True, "publicKey": _hash_field(public_key),
                             "signatureWireHex": signature.hex()}
            authorization_span = _span(tail_start, start)
    transaction = raw[transaction_start:start]
    txid = _sha256d_display(transaction)
    projection = {"hash": txid, "version": version, "overwintered": overwintered,
                  "versionGroupId": group_id, "expiryHeight": expiry_height, "saplingBalance": 0,
                  "rawSize": len(transaction), "lockTime": lock_time, "inputs": inputs,
                  "outputs": outputs, "joinSplits": projected_joinsplits,
                  "saplingSpends": [], "saplingCommitments": []}
    raw_sprout = None
    if version >= 2:
        raw_sprout = {
            "version": {"rawWord": raw_word, "rawWordWireHex": version_raw.hex(),
                        "unflaggedVersion": version, "overwintered": overwintered},
            "nativeSerialized": {"rawHex": transaction.hex(), "rawSize": len(transaction),
                                 "transactionHashDisplay": txid},
            "joinSplits": joinsplits,
            "authorization": authorization,
        }
        if overwintered:
            raw_sprout["groupId"] = _uint32_field(group_id, group_wire)
            raw_sprout["expiryHeight"] = _uint32_field(expiry_height, expiry_wire)
    spans = {"inputSpans": input_spans, "outputSpans": output_spans, "joinSplitSpans": joinsplit_spans,
             "authorizationSpan": authorization_span}
    if overwinter:
        spans.update(groupSpan=group_span, expirySpan=expiry_span)
    return {"start": transaction_start, "stop": start, "projection": projection,
            "rawSprout": raw_sprout, "spans": spans}


def parse_block(raw: bytes, *, overwinter: bool = False) -> Json:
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
        transaction = _parse_transaction(raw, offset, overwinter=overwinter)
        transactions.append(transaction)
        offset = transaction["stop"]
    if offset != len(raw):
        _fail("trailing block bytes")
    header = raw[:header_stop]
    block_projection = {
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
            "transactions": transactions, "projection": block_projection}


def _v2_empty(raw_word: int, lock_time: int = 0) -> bytes:
    if not 2 <= raw_word <= 0x7FFFFFFF:
        _fail("synthetic effective-V2 raw word outside supported unflagged range")
    return (raw_word.to_bytes(4, "little") + _compact(0) + _compact(0)
            + lock_time.to_bytes(4, "little") + _compact(0))


def _v2_joinsplits(raw_word: int, lock_time: int, joinsplits: list[bytes], authorization: bytes) -> bytes:
    if any(len(item) != JOIN_SPLIT_BYTES for item in joinsplits):
        _fail("synthetic JoinSplit width differs")
    if len(authorization) != AUTHORIZATION_BYTES:
        _fail("synthetic JoinSplit authorization width differs")
    return (raw_word.to_bytes(4, "little") + _compact(0) + _compact(0)
            + lock_time.to_bytes(4, "little") + _compact(len(joinsplits))
            + b"".join(joinsplits) + authorization)


def _authorization(raw_sprout: Json) -> bytes:
    authorization = raw_sprout["authorization"]
    if not authorization["present"]:
        _fail("positive source JoinSplit lacks authorization")
    return bytes.fromhex(authorization["publicKey"]["wireHex"] + authorization["signatureWireHex"])


def _digest_domain(raw: bytes, span: list[int], algorithm: str) -> Json:
    preimage = raw[slice(*span)]
    if algorithm == "sha256":
        digest = hashlib.sha256(preimage).hexdigest()
    elif algorithm == "sha256d-display":
        digest = _sha256d_display(preimage)
    else:
        _fail(f"unknown digest algorithm {algorithm}")
    return {"span": span, "algorithm": algorithm, "digest": digest, "preimageHex": preimage.hex()}


def case_record(identifier: str, family: str, raw: bytes, focus_index: int, provenance: Json,
                *, overwinter: bool = False) -> Json:
    parsed = parse_block(raw, overwinter=overwinter)
    if focus_index >= len(parsed["transactions"]):
        _fail(f"{identifier}: focus transaction outside block")
    focus = parsed["transactions"][focus_index]
    if focus["rawSprout"] is None or focus["rawSprout"]["version"]["overwintered"] != overwinter:
        _fail(f"{identifier}: focus transaction has the wrong Sprout representation")
    raw_sprout = [{**item["rawSprout"], "txIndex": index}
                  for index, item in enumerate(parsed["transactions"]) if item["rawSprout"] is not None]
    expected = {"block": parsed["projection"], "rawSproutTransactions": raw_sprout}
    transaction_spans = [_span(item["start"], item["stop"]) for item in parsed["transactions"]]
    post_checks = {
        "block": {"headerSpan": _span(0, parsed["headerStop"]),
                  "countSpan": _span(parsed["headerStop"], parsed["transactionCountStop"]),
                  "transactionSpans": transaction_spans},
        "transaction": {"index": focus_index, "span": _span(focus["start"], focus["stop"]),
                        **focus["spans"]},
        "digestDomains": {
            "rawBlock": _digest_domain(raw, _span(0, len(raw)), "sha256"),
            "header": _digest_domain(raw, _span(0, parsed["headerStop"]), "sha256d-display"),
            "transactions": [_digest_domain(raw, span, "sha256d-display") for span in transaction_spans],
        },
    }
    return {"id": identifier, "family": family, "raw": raw, "provenance": provenance,
            "expected": expected, "postChecks": post_checks}
