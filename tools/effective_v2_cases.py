"""Independent effective-V2/Sprout byte expectations for the native component.

This module deliberately contains a small, direct parser for the pinned legacy
layout.  It does not import a production encoder or Lean decoder: every record
below is reconstructed from original bytes or from explicitly assembled test
bytes.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import json
from pathlib import Path
from typing import Any


HEADER_FIXED_BYTES = 140
JOIN_SPLIT_BYTES = 1802
JOIN_SPLIT_PROOF_OFFSET = 304
JOIN_SPLIT_PROOF_BYTES = 296
JOIN_SPLIT_CIPHERTEXT_OFFSET = 600
CIPHERTEXT_BYTES = 601
AUTHORIZATION_BYTES = 96
MAINNET_VECTOR = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-347-499.txt")
SPROUT_MANIFEST = Path("fixtures/historical/sprout/manifest.json")
SPROUT_INDEX = Path("fixtures/historical/sprout/prefix.index.jsonl")
SPROUT_BLOCKS = Path("fixtures/historical/sprout/blocks")
NATIVE_PIN = "0512e9eb00f97172346e0fac854625d59771e4f7"


Json = dict[str, Any]


def _fail(detail: str) -> None:
    raise ValueError(f"effective-V2 fixture: {detail}")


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


def _parse_input(raw: bytes, start: int) -> tuple[Json, int, list[int]]:
    item_start = start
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


def _parse_transaction(raw: bytes, start: int) -> Json:
    transaction_start = start
    version_raw, start = _take(raw, start, 4, "transaction version")
    raw_word = int.from_bytes(version_raw, "little")
    overwintered = bool(raw_word >> 31)
    version = raw_word & 0x7FFFFFFF
    if overwintered:
        _fail("fixture contains an Overwintered transaction outside effective-V2 scope")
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
    projection = {"hash": _sha256d_display(transaction), "version": version, "overwintered": False,
                  "versionGroupId": 0, "expiryHeight": 0, "saplingBalance": 0,
                  "rawSize": len(transaction), "lockTime": lock_time, "inputs": inputs,
                  "outputs": outputs, "joinSplits": projected_joinsplits,
                  "saplingSpends": [], "saplingCommitments": []}
    raw_sprout = None
    if version >= 2:
        raw_sprout = {
            "version": {"rawWord": raw_word, "rawWordWireHex": version_raw.hex(),
                        "unflaggedVersion": version, "overwintered": False},
            "nativeSerialized": {"rawHex": transaction.hex(), "rawSize": len(transaction),
                                 "transactionHashDisplay": _sha256d_display(transaction)},
            "joinSplits": joinsplits,
            "authorization": authorization,
        }
    return {"start": transaction_start, "stop": start, "projection": projection,
            "rawSprout": raw_sprout, "spans": {"inputSpans": input_spans,
                                                   "outputSpans": output_spans,
                                                   "joinSplitSpans": joinsplit_spans,
                                                   "authorizationSpan": authorization_span}}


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
        transaction = _parse_transaction(raw, offset)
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


def _source_rows(root: Path) -> dict[str, Json]:
    rows = {}
    for line in (root / SPROUT_INDEX).read_text(encoding="utf-8").splitlines():
        item = json.loads(line)
        rows[item["path"]] = item
    return rows


def _original(root: Path, number: int, *, expected_sha256: str, expected_span: list[int],
              input_count: int, output_count: int, vpub_old: int, vpub_new: int) -> Json:
    path = SPROUT_BLOCKS / f"0000000{number}.raw"
    raw = (root / path).read_bytes()
    parsed = parse_block(raw)
    row = _source_rows(root)[f"blocks/{path.name}"]
    focus = parsed["transactions"][1]["projection"]
    if (hashlib.sha256(raw).hexdigest(), parsed["transactions"][1]["start"], parsed["transactions"][1]["stop"],
            len(focus["inputs"]), len(focus["outputs"]), len(focus["joinSplits"]),
            focus["joinSplits"][0]["vpubOld"], focus["joinSplits"][0]["vpubNew"]) != (
                expected_sha256, *expected_span, input_count, output_count, 1, vpub_old, vpub_new):
        _fail(f"configured original {number} differs from independent expectation")
    return {"raw": raw, "parsed": parsed, "provenance": {
        "kind": "original-configured-sprout", "fixturePath": str(path), "indexRecord": row,
        "nativeAuthority": {"sourcePin": NATIVE_PIN, "source": "pinned zcashd 2.0.7"},
        "expectation": {"transactionIndex": 1, "span": expected_span, "inputs": input_count,
                        "outputs": output_count, "joinSplits": 1, "vpubOld": vpub_old, "vpubNew": vpub_new},
    }}


def _mainnet(root: Path) -> Json:
    encoded = (root / MAINNET_VECTOR).read_text(encoding="utf-8")
    raw = bytes.fromhex(encoded)
    parsed = parse_block(raw)
    focus = parsed["transactions"][5]
    if (len(raw), hashlib.sha256(raw).hexdigest(), parsed["headerStop"], len(parsed["transactions"]),
            focus["start"], focus["stop"], focus["projection"]["hash"],
            len(focus["rawSprout"]["joinSplits"]), len(focus["projection"]["inputs"]),
            len(focus["projection"]["outputs"])) != (
                47626, "858097f1d446f7536a93ecc04f4a578c09f2b2aac4cc2e0ed8894889d0989f08", 1487,
                10, 3951, 5860, "f0d641d82bbccf78bac001af0511ef56c29077cc278c4fb0a275803d0494f50a",
                1, 0, 0):
        _fail("Mainnet original differs from independent expectation")
    if {item["projection"]["version"] for item in parsed["transactions"]} != {1, 2}:
        _fail("Mainnet original is not a mixed V1/effective-V2 block")
    return {"raw": raw, "parsed": parsed, "provenance": {
        "kind": "original-mainnet-vector",
        "distribution": {"repository": "https://github.com/ZcashFoundation/zebra",
                         "path": str(MAINNET_VECTOR),
                         "textSha256": hashlib.sha256(encoded.encode()).hexdigest()},
        "nativeAuthority": {"sourcePin": NATIVE_PIN, "source": "pinned zcashd 2.0.7"},
        "parentBlock": {"blockHashDisplay": parsed["projection"]["hash"],
                        "rawSha256": hashlib.sha256(raw).hexdigest(), "decodedBytes": len(raw)},
        "extraction": "Full original block retained; transaction index is selected by independently parsed count/order.",
        "expectation": {"decodedBytes": 47626, "headerBytes": 1487, "transactions": 10,
                        "transactionIndex": 5, "span": [3951, 5860], "transactionIdDisplay": focus["projection"]["hash"]},
    }}


def _block_from_transaction(header: bytes, transaction: bytes) -> bytes:
    return header + _compact(1) + transaction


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


def _synthetic(root: Path, originals: tuple[Json, Json]) -> list[Json]:
    first, second = originals
    header = first["raw"][:first["parsed"]["headerStop"]]
    first_raw = first["parsed"]["transactions"][1]["rawSprout"]
    second_raw = second["parsed"]["transactions"][1]["rawSprout"]
    first_joinsplit = bytes.fromhex(first_raw["joinSplits"][0]["wireHex"])
    second_joinsplit = bytes.fromhex(second_raw["joinSplits"][0]["wireHex"])
    if first_joinsplit == second_joinsplit:
        _fail("asymmetric multi-JoinSplit source records unexpectedly agree")
    authorization = _authorization(first_raw)
    multi = _block_from_transaction(header, _v2_joinsplits(2, 0xA1B2C3D4,
                                                             [first_joinsplit, second_joinsplit], authorization))
    high_value = bytearray(first_joinsplit)
    high_value[:8] = (0x8000000000000001).to_bytes(8, "little")
    if int.from_bytes(high_value[:8], "little", signed=True) != -0x7FFFFFFFFFFFFFFF:
        _fail("high-bit native CAmount fixture is not the required signed interpretation")
    high_bit = _block_from_transaction(header, _v2_joinsplits(2, 0x10203040, [bytes(high_value)], authorization))
    empty2 = _v2_empty(2)
    if len(empty2) != 11:
        _fail("zero-JoinSplit effective-V2 fixture is not the required 11-byte minimum")
    zero = _block_from_transaction(header, empty2)
    raw4 = _block_from_transaction(header, _v2_joinsplits(4, 0x11223344, [first_joinsplit], authorization))
    raw_max = _block_from_transaction(header, _v2_empty(0x7FFFFFFF, 0x55667788))
    return [
        {"id": "asymmetric-multi-joinsplit", "family": "asymmetric-multi-joinsplit",
         "raw": multi, "focus": 0, "provenance": {"kind": "synthetic-composed", "rawVersionWord": 2,
         "sourceJoinSplits": [first["provenance"]["fixturePath"], second["provenance"]["fixturePath"]],
         "proofDisposition": "Native project parsing only; reused original serialized proof representations, not proof verification."}},
        {"id": "high-bit-source-vpub", "family": "high-bit-amount-adapter", "raw": high_bit, "focus": 0,
         "provenance": {"kind": "synthetic-raw-amount", "rawVersionWord": 2, "sourceJoinSplit": first["provenance"]["fixturePath"],
         "amountDisposition": "The source uint64 9223372036854775809 projects to native signed CAmount -9223372036854775807; project is not admission or proof verification."}},
        {"id": "zero-joinsplits", "family": "zero-joinsplit-tail", "raw": zero, "focus": 0,
         "provenance": {"kind": "synthetic-zero-joinsplit", "rawVersionWord": 2,
                        "expectation": "11-byte effective-V2 transaction with no authorization tail."}},
        {"id": "unflagged-alias-4", "family": "unflagged-version-alias", "raw": raw4, "focus": 0,
         "provenance": {"kind": "synthetic-version-alias", "rawVersionWord": 4,
                        "sourceJoinSplit": first["provenance"]["fixturePath"],
                        "expectation": "Unflagged raw 4 keeps BCTV14 legacy layout and its original word."}},
        {"id": "unflagged-alias-max", "family": "unflagged-version-alias", "raw": raw_max, "focus": 0,
         "provenance": {"kind": "synthetic-version-alias", "rawVersionWord": 0x7FFFFFFF,
                        "expectation": "Largest supported unflagged word retains the effective-V2 layout."}},
    ]


def _digest_domain(raw: bytes, span: list[int], algorithm: str) -> Json:
    preimage = raw[slice(*span)]
    if algorithm == "sha256":
        digest = hashlib.sha256(preimage).hexdigest()
    elif algorithm == "sha256d-display":
        digest = _sha256d_display(preimage)
    else:
        _fail(f"unknown digest algorithm {algorithm}")
    return {"span": span, "algorithm": algorithm, "digest": digest, "preimageHex": preimage.hex()}


def _negative_records(expected: Json, post_checks: Json, focus: Json) -> list[Json]:
    """Return independent complete-DTO edits plus raw and digest disagreement shapes."""
    tx_index = focus["index"]
    raw_focus, = [item for item in expected["rawSproutTransactions"] if item["txIndex"] == tx_index]
    projected_joinsplits = expected["block"]["transactions"][tx_index]["joinSplits"]
    records: list[Json] = []

    def typed(identifier: str, mutate) -> None:
        candidate = deepcopy(expected["block"])
        mutate(candidate)
        if candidate == expected["block"]:
            _fail(f"{identifier} did not alter the complete block record")
        records.append({"id": identifier, "kind": "full-projection-disagreement",
                        "record": candidate, "expectedOutcome": "nativeMismatch"})

    typed("full-projection-raw-size",
          lambda candidate: candidate["transactions"][tx_index].__setitem__(
              "rawSize", candidate["transactions"][tx_index]["rawSize"] + 1))
    if raw_focus["version"]["rawWord"] == 4:
        typed("full-projection-version",
              lambda candidate: candidate["transactions"][tx_index].__setitem__(
                  "version", candidate["transactions"][tx_index]["version"] + 1))
    if projected_joinsplits:
        typed("full-projection-joinsplit-vpub",
              lambda candidate: candidate["transactions"][tx_index]["joinSplits"][0].__setitem__(
                  "vpubOld", candidate["transactions"][tx_index]["joinSplits"][0]["vpubOld"] + 1))
        typed("full-projection-joinsplit-anchor",
              lambda candidate: candidate["transactions"][tx_index]["joinSplits"][0].__setitem__(
                  "anchor", ("0" if candidate["transactions"][tx_index]["joinSplits"][0]["anchor"][0] != "0" else "1")
                  + candidate["transactions"][tx_index]["joinSplits"][0]["anchor"][1:]))
    if len(projected_joinsplits) > 1:
        typed("full-projection-joinsplit-order",
              lambda candidate: candidate["transactions"][tx_index]["joinSplits"].reverse())

    raw_sprout = deepcopy(expected["rawSproutTransactions"])
    raw_position, = [position for position, item in enumerate(raw_sprout) if item["txIndex"] == tx_index]
    raw_sprout[raw_position]["version"]["rawWord"] ^= 1
    if raw_sprout == expected["rawSproutTransactions"]:
        _fail("raw-observation negative did not alter the complete Sprout record inventory")
    records.append({"id": "raw-observation-disagreement", "kind": "raw-observation-disagreement",
                    "record": raw_sprout, "expectedOutcome": "nativeMismatch"})

    transaction_digests = deepcopy(post_checks["digestDomains"]["transactions"])
    supplied = bytearray.fromhex(transaction_digests[tx_index]["preimageHex"])
    if not supplied:
        _fail("digest-domain negative has an empty transaction preimage")
    supplied[0] ^= 1
    transaction_digests[tx_index]["preimageHex"] = bytes(supplied).hex()
    if transaction_digests == post_checks["digestDomains"]["transactions"]:
        _fail("digest-domain negative did not alter the ordered digest inventory")
    records.append({"id": "digest-domain-transaction", "kind": "digest-domain-transaction",
                    "record": transaction_digests, "expectedOutcome": "digestDomainMismatch"})
    return records


def _case(identifier: str, family: str, raw: bytes, focus_index: int, provenance: Json) -> Json:
    parsed = parse_block(raw)
    if focus_index >= len(parsed["transactions"]):
        _fail(f"{identifier}: focus transaction outside block")
    focus = parsed["transactions"][focus_index]
    if focus["rawSprout"] is None:
        _fail(f"{identifier}: focus transaction is not effective-V2")
    raw_sprout = []
    for index, transaction in enumerate(parsed["transactions"]):
        if transaction["rawSprout"] is not None:
            item = deepcopy(transaction["rawSprout"])
            item["txIndex"] = index
            raw_sprout.append(item)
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
    case = {"id": identifier, "family": family, "raw": raw, "provenance": provenance,
            "expected": expected, "postChecks": post_checks}
    case["negativeRecords"] = _negative_records(expected, post_checks, {"index": focus_index})
    return case


def cases(root: Path) -> list[Json]:
    first = _original(root, 101,
                      expected_sha256="1273d3b2b06f6864c4bfc91c37cd385a9c3ae27e1ebc5e9e52cea5fa970727df",
                      expected_span=[298, 2388], input_count=1, output_count=1,
                      vpub_old=500000000, vpub_new=0)
    second = _original(root, 102,
                       expected_sha256="8b07016f5bc7d2ec838121cae5a2527df4f589e11ac920706c0ea72759fe84d6",
                       expected_span=[298, 2241], input_count=0, output_count=1,
                       vpub_old=0, vpub_new=500000000)
    original = [
        _case("original-configured-sprout-101", "original-configured-sprout", first["raw"], 1, first["provenance"]),
        _case("original-configured-sprout-102", "original-configured-sprout", second["raw"], 1, second["provenance"]),
    ]
    mainnet = _mainnet(root)
    original.append(_case("original-mainnet-mixed-v2", "original-mainnet-mixed-v2", mainnet["raw"], 5,
                          mainnet["provenance"]))
    return [*original, *(_case(item["id"], item["family"], item["raw"], item["focus"], item["provenance"])
                         for item in _synthetic(root, (first, second)))]


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    if assets is None or archives is None:
        raise FileNotFoundError("effective-V2 component requires --inputs and original --source-archives")
    from observations import identity

    profile_path = root / "profiles/zcash-historical-mainnet-v2.json"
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
    return [identity(profile_path), archive, *parameters, identity(root / SPROUT_MANIFEST),
            identity(root / SPROUT_INDEX), identity(root / SPROUT_BLOCKS / "0000000101.raw"),
            identity(root / SPROUT_BLOCKS / "0000000102.raw"), identity(root / MAINNET_VECTOR)]
