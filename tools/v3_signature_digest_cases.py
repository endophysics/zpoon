"""Independent ZIP 143 fixtures and a Python ``hashlib`` reference.

This module parses V3 transaction bytes itself.  It does not import the Lean
codec, native serializer, or a production signature-hash implementation.
``v3_cases`` is used only to retain its checksum-pinned original block frames
and their canonical block wrapper.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Iterable

import v3_cases
from observations import identity


Json = dict[str, Any]
V3_WORD = 0x80000003
V3_GROUP = 0x03C48270
V3_VECTOR = Path("vendor/zebra/zebra-test/src/zip0143.rs")
V3_VECTOR_SHA256 = "d79e6d55874c55f8f2840ba0de218197dc712292b5a7340d30d64303bdce2936"
PORTABLE_VECTOR = Path("fixtures/zip143/zip_0143_edge_cases.json")
PORTABLE_VECTOR_SHA256 = "945bfd2cdd5087ae6941088191e6383ab37132e6a49ecefd5abc19138fdcd44c"
PORTABLE_UPSTREAM_BASE = "78321beacb0e0477e33cd002b56585a107c2708c"
PORTABLE_GENERATOR_SHA256 = "f82e8f466872a2f0287281c30e9756fc1a937a58f81063d2ecfe42c517d48dd9"
PORTABLE_FAMILY = "zip143-portable-vectors"
_PORTABLE_COLUMNS = "tx, script_code, transparent_input, hash_type, amount, consensus_branch_id, sighash"
_PORTABLE_PROVENANCE = ["From https://github.com/zcash/zcash-test-vectors/blob/master/zcash_test_vectors/zip_0143_edge_cases.py"]
_PORTABLE_MODES = {1: "all", 2: "none", 3: "single", 0x81: "all-acp", 0x82: "none-acp", 0x83: "single-acp"}
_PORTABLE_BOUNDARIES = {0: b"\x00", 252: b"\xfc", 253: b"\xfd\xfd\x00"}
_MAX_MONEY = 21_000_000 * 100_000_000
NATIVE_PIN = "0512e9eb00f97172346e0fac854625d59771e4f7"
MAX_U32 = (1 << 32) - 1
MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1
ZERO32 = b"\x00" * 32
PERSONALIZATIONS = {
    "prevouts": b"ZcashPrevoutHash",
    "sequence": b"ZcashSequencHash",
    "outputs": b"ZcashOutputsHash",
    "joinSplits": b"ZcashJSplitsHash",
}
FINAL_PREFIX = b"ZcashSigHash"
PRIMITIVE_KATS = {
    "primitive-prevouts-empty": "d53a633bbecf82fe9e9484d8a0e727c73bb9e68c96e72dec30144f6a84afa136",
    "primitive-prevouts-127": "6a010e52ba1ed2c94f5587c5177dc0644c2ac1807845b929369939c8d686524e",
    "primitive-prevouts-128": "97acf9a7b2989a94d5856bcdef6d8518674a7c586c916213c9f184f220466818",
    "primitive-prevouts-129": "6ca06ba2d3ff381180a190424859fccbe6f277b959c8189dda6eecca5b63520d",
    "primitive-sequence-empty": "a5f25f01959361ee6eb56a7401210ee268226f6ce764a4f10b7f29e54db37272",
    "primitive-sequence-127": "73af35204ecad03b0d6cbc2f51a5c4b9d09cb41215271de458a0e31f6c019171",
    "primitive-sequence-128": "78023accd2fa5a69cf0aba0f49835e5c9a74ba80c579ac038cf8ab04fe505ff6",
    "primitive-sequence-129": "1cbd76b03133fc3cccc98da7672676d3c17171634280b26acc8b9c56c7fb1ea3",
    "primitive-outputs-empty": "869eda84eecf7257f9979a4848bbf52f4969a5736594ab7ba41452e7bb906824",
    "primitive-outputs-127": "ed8d1733bdc62d52886a4072ac31976242712b55923d64acc7b6de07bf5fe02f",
    "primitive-outputs-128": "5a9ccf632a3010e7801046189260d26c9ee843c863b36c101805ca3103a08c24",
    "primitive-outputs-129": "84c05b14cc5e3c37200c680f917ccd91f0dfaff85ef7c58cb2ea464a31e5004e",
    "primitive-joinSplits-empty": "afc89126479dda44167ecfbc40e016b7dc092e5c856856ea406bfa9ba8261028",
    "primitive-joinSplits-127": "c95afa668bacd1787941d12cdb9f9fc10af98281a5f90dc7a7344c247c7e2276",
    "primitive-joinSplits-128": "eee9c37e52de3efd36f07d7bc6f9517afbdc1c0e67573cb593aceb6ca33b0a94",
    "primitive-joinSplits-129": "fccdab2af32fb34a19ffa2422af1477b54ed2d2c78558352a5e3f2d0d3ee71bb",
    "primitive-final-empty": "4236609730802a8c994f029d6a9b7bec24045f37fb3f3416c2f6e30490f875cd",
    "primitive-final-127": "67c913b0e8fdd94722cda7c9230c244502affbca239ec39160e592c5c46687e1",
    "primitive-final-128": "6a9d442896b10348141c9e91047583b18974123a116b7d0473d1c51b0ca73368",
    "primitive-final-129": "797b129b5c296bde30ab516a8e5a9c1f66c8857d87e94749c522f417b9b01142",
}


class ReferenceError(ValueError):
    """A precise reference-fixture failure, never an admission decision."""


def _fail(detail: str) -> None:
    raise ReferenceError(f"ZIP 143 fixture: {detail}")


def _exact(actual: object, expected: object) -> bool:
    """JSON equality that does not treat true, 1, and 1.0 as interchangeable."""
    return json.dumps(actual, sort_keys=True, separators=(",", ":")) == json.dumps(
        expected, sort_keys=True, separators=(",", ":")
    )


def compact(value: int) -> bytes:
    if value < 0 or value > (1 << 64) - 1:
        _fail("CompactSize integer is outside UInt64")
    if value < 253:
        return bytes((value,))
    if value <= 0xFFFF:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= MAX_U32:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")


def _read_compact(raw: bytes, at: int, label: str) -> tuple[int, int]:
    if at >= len(raw):
        _fail(f"truncated {label} CompactSize")
    lead = raw[at]
    if lead < 253:
        return lead, at + 1
    width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 1 << 32)}[lead]
    stop = at + 1 + width
    if stop > len(raw):
        _fail(f"truncated {label} CompactSize payload")
    value = int.from_bytes(raw[at + 1:stop], "little")
    if value < minimum:
        _fail(f"noncanonical {label} CompactSize")
    return value, stop


def _take(raw: bytes, at: int, width: int, label: str) -> tuple[bytes, int]:
    stop = at + width
    if stop > len(raw):
        _fail(f"truncated {label}")
    return raw[at:stop], stop


@dataclass(frozen=True)
class Input:
    outpoint: bytes
    script_sig: bytes
    sequence: bytes


@dataclass(frozen=True)
class Output:
    wire: bytes


@dataclass(frozen=True)
class Transaction:
    raw: bytes
    version: bytes
    group: bytes
    inputs: tuple[Input, ...]
    outputs: tuple[Output, ...]
    lock_time: bytes
    expiry_height: bytes
    join_splits: tuple[bytes, ...]
    join_split_pubkey: bytes | None
    join_split_signature: bytes | None


def parse_transaction(raw: bytes) -> Transaction:
    """Parse exactly one flagged V3 transaction from its native wire bytes."""
    at = 0
    version, at = _take(raw, at, 4, "V3 version")
    if int.from_bytes(version, "little") != V3_WORD:
        _fail("transaction is not flagged V3")
    group, at = _take(raw, at, 4, "V3 version group")
    if int.from_bytes(group, "little") != V3_GROUP:
        _fail("transaction has a non-Overwinter group")
    input_count, at = _read_compact(raw, at, "input count")
    inputs: list[Input] = []
    for number in range(input_count):
        outpoint, at = _take(raw, at, 36, f"input {number} outpoint")
        size, at = _read_compact(raw, at, f"input {number} script")
        script, at = _take(raw, at, size, f"input {number} script")
        sequence, at = _take(raw, at, 4, f"input {number} sequence")
        inputs.append(Input(outpoint, script, sequence))
    output_count, at = _read_compact(raw, at, "output count")
    outputs: list[Output] = []
    for number in range(output_count):
        start = at
        _, at = _take(raw, at, 8, f"output {number} amount")
        size, at = _read_compact(raw, at, f"output {number} script")
        _, at = _take(raw, at, size, f"output {number} script")
        outputs.append(Output(raw[start:at]))
    lock_time, at = _take(raw, at, 4, "lock time")
    expiry_height, at = _take(raw, at, 4, "expiry height")
    join_count, at = _read_compact(raw, at, "JoinSplit count")
    joins: list[bytes] = []
    for number in range(join_count):
        item, at = _take(raw, at, 1802, f"JoinSplit {number}")
        joins.append(item)
    public_key = signature = None
    if joins:
        public_key, at = _take(raw, at, 32, "JoinSplit public key")
        signature, at = _take(raw, at, 64, "JoinSplit signature")
    if at != len(raw):
        _fail("trailing transaction bytes")
    return Transaction(raw, version, group, tuple(inputs), tuple(outputs), lock_time,
                       expiry_height, tuple(joins), public_key, signature)


def _hash(personalization: bytes, message: bytes) -> bytes:
    if len(personalization) != 16:
        _fail("BLAKE2b personalization does not have 16 bytes")
    return hashlib.blake2b(message, digest_size=32, person=personalization).digest()


def _context(branch: int, raw_hash_type: int, target: Json) -> Json:
    if not 0 <= branch <= MAX_U32 or not 0 <= raw_hash_type <= MAX_U32:
        _fail("fixture context UInt32 is outside range")
    if target["kind"] == "transparent":
        amount = target["amount"]
        if type(target["index"]) is not int or target["index"] < 0:
            _fail("fixture transparent index is not a natural")
        if type(amount) is not int or not MIN_I64 <= amount <= MAX_I64:
            _fail("fixture transparent amount is outside Int64")
        script = bytes.fromhex(target["scriptCode"])
        if len(script) > (1 << 64) - 1:
            _fail("fixture script exceeds CompactSize UInt64")
    elif target != {"kind": "none"}:
        _fail("fixture target shape is invalid")
    return {"branchId": branch, "rawHashType": raw_hash_type, "target": target}


def no_input(branch: int, raw_hash_type: int) -> Json:
    return _context(branch, raw_hash_type, {"kind": "none"})


def transparent(branch: int, raw_hash_type: int, index: int, script_code: bytes, amount: int) -> Json:
    return _context(branch, raw_hash_type, {
        "kind": "transparent", "index": index, "scriptCode": script_code.hex(), "amount": amount,
    })


def _target(context: Json, tx: Transaction) -> tuple[Input | None, bytes, int]:
    target = context["target"]
    if target["kind"] == "none":
        return None, b"", 0
    index = target["index"]
    if index >= len(tx.inputs):
        _fail("transparent input index is outside the transaction")
    script = bytes.fromhex(target["scriptCode"])
    amount = target["amount"]
    if not MIN_I64 <= amount <= MAX_I64:
        _fail("transparent amount cannot be represented as Int64")
    return tx.inputs[index], script, index


def reference(raw: bytes, context: Json) -> Json:
    """Build every ZIP 143 field and personalized BLAKE2b transcript."""
    tx = parse_transaction(raw)
    branch = context.get("branchId")
    raw_type = context.get("rawHashType")
    if type(branch) is not int or not 0 <= branch <= MAX_U32:
        _fail("branch ID is outside UInt32")
    if type(raw_type) is not int or not 0 <= raw_type <= MAX_U32:
        _fail("raw hash type is outside UInt32")
    selected, script, selected_index = _target(context, tx)
    base, anyone_can_pay = raw_type & 0x1F, bool(raw_type & 0x80)
    all_like = base not in (2, 3)
    entries: list[Json] = []

    def component(stage: str, enabled: bool, message: bytes) -> bytes:
        if not enabled:
            return ZERO32
        person = PERSONALIZATIONS[stage]
        digest = _hash(person, message)
        entries.append({"stage": stage, "index": selected_index, "personalization": person.hex(),
                        "input": message.hex(), "digest": digest.hex()})
        return digest

    prevouts = component("prevouts", not anyone_can_pay, b"".join(item.outpoint for item in tx.inputs))
    sequence = component("sequence", not anyone_can_pay and base not in (2, 3),
                         b"".join(item.sequence for item in tx.inputs))
    outputs_enabled = all_like or (base == 3 and selected is not None and selected_index < len(tx.outputs))
    if all_like:
        output_message = b"".join(item.wire for item in tx.outputs)
    elif outputs_enabled:
        output_message = tx.outputs[selected_index].wire
    else:
        output_message = b""
    outputs = component("outputs", outputs_enabled, output_message)
    joins_enabled = bool(tx.join_splits)
    join_message = b"".join(tx.join_splits) + (tx.join_split_pubkey or b"")
    joins = component("joinSplits", joins_enabled, join_message)
    final_person = FINAL_PREFIX + branch.to_bytes(4, "little")
    if len(final_person) != 16:
        _fail("final personalization is not 16 bytes")
    final = (tx.version + tx.group + prevouts + sequence + outputs + joins + tx.lock_time + tx.expiry_height
             + raw_type.to_bytes(4, "little"))
    if selected is not None:
        # The transparent suffix keeps the raw selected outpoint and sequence.
        # It intentionally does not include the input's scriptSig.
        final += (selected.outpoint + compact(len(script)) + script
                  + int(context["target"]["amount"]).to_bytes(8, "little", signed=True)
                  + selected.sequence)
    final_digest = _hash(final_person, final)
    final_entry = {"stage": "final", "index": selected_index, "personalization": final_person.hex(),
                   "input": final.hex(), "digest": final_digest.hex()}
    return {"digest": final_digest.hex(), "components": entries, "final": final_entry,
            "selection": {"base": base, "anyoneCanPay": anyone_can_pay, "allLike": all_like,
                          "outputsEnabled": outputs_enabled, "joinSplitsEnabled": joins_enabled},
            "lengths": {"final": len(final), "components": {item["stage"]: len(bytes.fromhex(item["input"]))
                                                        for item in entries}}}


def _request_trace(job: int, occurrence: int, expected: Json) -> list[Json]:
    requests = [{key: entry[key] for key in ("stage", "index", "personalization", "input")}
                for entry in [*expected["components"], expected["final"]]]
    requests = [{"job": job, "occurrence": occurrence, **item} for item in requests]
    replies = [{**request, "digest": digest}
               for request, digest in zip(requests,
                                          [*(item["digest"] for item in expected["components"]),
                                           expected["final"]["digest"]], strict=True)]
    component_trace = {"requests": requests[:-1], "replies": replies[:-1]}
    final_trace = {"requests": requests[-1:], "replies": replies[-1:]}
    return [component_trace, final_trace] if component_trace["requests"] else [final_trace]


def trace(job: int, occurrence: int, raw: bytes, context: Json) -> list[Json]:
    return _request_trace(job, occurrence, reference(raw, context))


def _rust_blocks(text: str) -> list[str]:
    blocks, at = [], 0
    while True:
        start = text.find("TestVector {", at)
        if start < 0:
            return blocks
        depth, end = 0, start
        while end < len(text):
            if text[end] == "{":
                depth += 1
            elif text[end] == "}":
                depth -= 1
                if not depth:
                    blocks.append(text[start:end + 1])
                    at = end + 1
                    break
            end += 1
        else:
            _fail("unterminated Zebra TestVector literal")


def _rust_bytes(block: str, name: str) -> bytes:
    match = re.search(rf"\b{name}:\s*(?:vec!)?\[(.*?)\]", block, re.S)
    if match is None:
        _fail(f"Zebra vector omits {name}")
    tokens = re.findall(r"0x[0-9a-fA-F]{2}", match.group(1))
    if not tokens or re.sub(r"0x[0-9a-fA-F]{2}|[\s,]", "", match.group(1)):
        _fail(f"Zebra vector {name} has nonliteral bytes")
    return bytes(int(item, 16) for item in tokens)


def _rust_integer(block: str, name: str) -> int:
    match = re.search(rf"\b{name}:\s*(-?(?:0x[0-9a-fA-F]+|\d+))\s*,", block)
    if match is None:
        _fail(f"Zebra vector omits {name}")
    return int(match.group(1), 0)


def zebra_vectors(root: Path) -> list[Json]:
    """Read exactly ten source-pinned, literal Zebra Rust vectors."""
    path = root / V3_VECTOR
    text = path.read_text(encoding="utf-8")
    if hashlib.sha256(text.encode()).hexdigest() != V3_VECTOR_SHA256:
        _fail("pinned Zebra ZIP 143 vector file digest differs")
    vectors = []
    literals = [block for block in _rust_blocks(text) if "tx: vec![" in block]
    for number, block in enumerate(literals):
        input_match = re.search(r"\btransparent_input:\s*(None|Some\((\d+)\))\s*,", block)
        if input_match is None:
            _fail("Zebra vector omits transparent input")
        target = (no_input(_rust_integer(block, "consensus_branch_id"), _rust_integer(block, "hash_type"))
                  if input_match.group(1) == "None" else transparent(
                      _rust_integer(block, "consensus_branch_id"), _rust_integer(block, "hash_type"),
                      int(input_match.group(2)), _rust_bytes(block, "script_code"), _rust_integer(block, "amount")))
        vectors.append({"id": f"zebra-zip143-literal-{number:02d}", "family": "zip143-literal-vectors",
                        "tx": _rust_bytes(block, "tx"), "context": target,
                        "literalDigest": _rust_bytes(block, "sighash").hex(),
                        "provenance": {"kind": "literal-zebra-zip0143-rust", "vector": number,
                                       "revision": v3_cases.ZEBRA_PIN, "path": str(V3_VECTOR),
                                       "sha256": V3_VECTOR_SHA256}})
    if len(vectors) != 10:
        _fail(f"pinned Zebra ZIP 143 source yielded {len(vectors)} rather than ten vectors")
    return vectors


def _input(seed: int, index: int, script_sig: bytes, sequence: int) -> bytes:
    return bytes((seed,)) * 32 + index.to_bytes(4, "little") + compact(len(script_sig)) + script_sig + sequence.to_bytes(4, "little")


def _output(amount: int, script: bytes) -> bytes:
    if not MIN_I64 <= amount <= MAX_I64:
        _fail("synthetic output amount is outside Int64")
    return amount.to_bytes(8, "little", signed=True) + compact(len(script)) + script


def _joinsplit(seed: int) -> bytes:
    return bytes(((seed + offset) & 0xFF for offset in range(1802)))


def _transaction(inputs: Iterable[bytes], outputs: Iterable[bytes], *, lock: int = 0x10203040,
                 expiry: int = 0xA1B2C3D4, joins: Iterable[bytes] = ()) -> bytes:
    input_items, output_items, join_items = list(inputs), list(outputs), list(joins)
    if not 0 <= lock <= MAX_U32 or not 0 <= expiry <= MAX_U32:
        _fail("synthetic UInt32 field outside range")
    if any(len(item) != 1802 for item in join_items):
        _fail("synthetic JoinSplit does not have BCTV14 width")
    tail = b""
    if join_items:
        tail = bytes(range(32)) + bytes(range(64, 128))
    return (V3_WORD.to_bytes(4, "little") + V3_GROUP.to_bytes(4, "little") + compact(len(input_items))
            + b"".join(input_items) + compact(len(output_items)) + b"".join(output_items)
            + lock.to_bytes(4, "little") + expiry.to_bytes(4, "little") + compact(len(join_items))
            + b"".join(join_items) + tail)


def _asymmetric_transaction(*, joins: bool = True, descriptions: Iterable[bytes] | None = None) -> bytes:
    join_items = (list(descriptions) if descriptions is not None else [_joinsplit(0x31), _joinsplit(0x93)]) if joins else []
    return _transaction(
        [_input(0x11, 0x01020304, b"\x51\xab\x4f", 0x11223344),
         _input(0x22, 0xA0B0C0D0, b"\x52\xac", 0x55667788)],
        [_output(1_234_567, b"\x51\x6a\x00"), _output(-2, b"\x6a\x01\x7f"),
         _output(9_876_543, b"\x53\x87")], joins=join_items)


def _wrapper(header: bytes, tx: bytes) -> bytes:
    return header + compact(1) + tx


def _case(identifier: str, family: str, raw: bytes, context: Json, *, provenance: Json,
          literal: str | None = None, block: bytes | None = None, tx_index: int = 0,
          span: list[int] | None = None) -> Json:
    expected = reference(raw, context)
    if literal is not None and expected["digest"] != literal:
        _fail(f"{identifier}: independent Python construction differs from literal ZIP 143 digest")
    return {"id": identifier, "family": family, "tx": raw, "context": context, "expected": expected,
            "literalDigest": literal, "provenance": provenance, "block": block, "transactionIndex": tx_index,
            "span": span}


def _mode_cases(header: bytes, descriptions: tuple[bytes, ...]) -> list[Json]:
    raw = _asymmetric_transaction(descriptions=descriptions)
    result = []
    for identifier, word in (("all", 1), ("none", 2), ("single", 3), ("all-anyonecanpay", 0x81),
                             ("none-anyonecanpay", 0x82), ("single-anyonecanpay", 0x83)):
        result.append(_case(f"mode-{identifier}", "zip143-mode-selection", raw,
                            transparent(0x5BA81B19, word, 1, b"\x51\xab\x4f", 42),
                            provenance={"kind": "synthetic-asymmetric-v3", "mode": identifier,
                                        "purpose": "distinct inputs/outpoints/sequences/outputs expose selection"},
                            block=_wrapper(header, raw)))
    return result


def _raw_tag_sweep(header: bytes, descriptions: tuple[bytes, ...]) -> list[Json]:
    raw = _asymmetric_transaction(descriptions=descriptions)
    return [_case(f"raw-tag-{tag:03d}", "zip143-all-raw-byte-tags", raw,
                  transparent(0x5BA81B19, tag, 1, b"\x51\xab\x4f", 42),
                  provenance={"kind": "synthetic-asymmetric-v3", "rawHashType": tag,
                              "purpose": "all 256 raw signature-byte values; no normalization"},
                  block=_wrapper(header, raw)) for tag in range(256)]


def _edge_cases(header: bytes, descriptions: tuple[bytes, ...]) -> list[Json]:
    asymmetric = _asymmetric_transaction(descriptions=descriptions)
    no_joins = _asymmetric_transaction(joins=False)
    empty = _transaction([], [], joins=[])
    short_single = _transaction([_input(0x61, 0, b"\x51", 7), _input(0x62, 1, b"\x52", 9)],
                                [_output(7, b"\x51")], joins=[])
    script_lit = b"\xab\x51" + bytes(range(250))
    rows = [
        ("single-selected-output", "zip143-mode-selection", asymmetric, transparent(0x5BA81B19, 3, 1, b"", 0)),
        ("single-without-output", "zip143-mode-selection", short_single, transparent(0x5BA81B19, 3, 1, b"", 0)),
        ("empty-enabled-components", "zip143-empty-components", empty, no_input(0x5BA81B19, 1)),
        ("empty-disabled-components", "zip143-empty-components", empty, no_input(0x5BA81B19, 0x82)),
        ("no-input-with-joinsplits", "zip143-no-input-joinsplits", asymmetric, no_input(0x5BA81B19, 1)),
        ("no-input-without-joinsplits", "zip143-no-input-joinsplits", no_joins, no_input(0x5BA81B19, 1)),
        ("no-input-none", "zip143-no-input-joinsplits", asymmetric, no_input(0x5BA81B19, 2)),
        ("no-input-single", "zip143-no-input-joinsplits", asymmetric, no_input(0x5BA81B19, 3)),
        ("branch-le-01020304", "zip143-mode-selection", asymmetric, no_input(0x01020304, 1)),
        ("branch-le-04030201", "zip143-mode-selection", asymmetric, no_input(0x04030201, 1)),
        ("script-empty", "zip143-script-compactsize", asymmetric, transparent(0x5BA81B19, 1, 0, b"", 0)),
        ("script-252-literal", "zip143-script-compactsize", asymmetric, transparent(0x5BA81B19, 1, 0, script_lit, 0)),
        ("script-253-literal", "zip143-script-compactsize", asymmetric, transparent(0x5BA81B19, 1, 0, script_lit + b"\xac", 0)),
        ("amount-i64-min", "zip143-signed-amounts", asymmetric, transparent(0x5BA81B19, 1, 0, b"\x51", MIN_I64)),
        ("amount-i64-max", "zip143-signed-amounts", asymmetric, transparent(0x5BA81B19, 1, 0, b"\x51", MAX_I64)),
    ]
    cases = [_case(identifier, family, tx, context,
                   provenance={"kind": "synthetic-asymmetric-v3", "purpose": identifier},
                   block=_wrapper(header, tx)) for identifier, family, tx, context in rows]
    for word in (0x00000101, 0x01000001, 0x7FFFFFFF, 0x80000001, 0xFFFFFFFF, 0x80000083):
        cases.append(_case(f"upper-word-{word:08x}", "zip143-upper-word-tags", asymmetric,
                           transparent(0x10203040, word, 1, b"\x51", -7),
                           provenance={"kind": "synthetic-asymmetric-v3", "rawHashType": word,
                                       "purpose": "full UInt32 is serialized after mask selection"},
                           block=_wrapper(header, asymmetric)))
    return cases

def _joinsplit_cases(header: bytes, descriptions: tuple[bytes, ...]) -> list[Json]:
    raw = _asymmetric_transaction(descriptions=descriptions)
    tx = parse_transaction(raw)
    first = raw.find(tx.join_splits[0])
    if first < 0 or raw[first:first + 1802 * len(tx.join_splits)] != b"".join(tx.join_splits):
        _fail("cannot locate synthetic JoinSplit descriptions")

    def flip(offset: int) -> bytes:
        changed = bytearray(raw)
        changed[offset] ^= 1
        return bytes(changed)

    key_at = first + 1802 * len(tx.join_splits)
    rows = [
        ("joinsplit-baseline", raw, "complete descriptions and transaction public key selected"),
        ("joinsplit-proof-change", flip(first + 305), "included BCTV14 proof payload byte changes"),
        ("joinsplit-body-change", flip(first + 600), "included BCTV14 ciphertext body byte changes"),
        ("joinsplit-public-key-change", flip(key_at), "included transaction JoinSplit public key changes"),
        ("joinsplit-signature-excluded", flip(key_at + 32), "excluded JoinSplit authorization signature changes"),
    ]
    context = no_input(0x5BA81B19, 1)
    cases = [_case(identifier, "zip143-joinsplit-selection", candidate, context,
                   provenance={"kind": "synthetic-multi-joinsplit-v3", "purpose": purpose},
                   block=_wrapper(header, candidate)) for identifier, candidate, purpose in rows]
    if cases[0]["expected"]["digest"] != cases[-1]["expected"]["digest"]:
        _fail("JoinSplit signature unexpectedly affects ZIP 143 reference")
    if any(cases[0]["expected"]["digest"] == item["expected"]["digest"] for item in cases[1:-1]):
        _fail("included JoinSplit mutation collided with baseline digest")
    return cases




def _source_joinsplits(original: Json) -> tuple[bytes, ...]:
    selected = []
    for index in (2, 3):
        record, = [item for item in original["expected"]["rawSproutTransactions"] if item["txIndex"] == index]
        selected.append(bytes.fromhex(record["joinSplits"][0]["wireHex"]))
    if len(selected) != 2 or any(len(item) != 1802 for item in selected) or selected[0] == selected[1]:
        _fail("canonical original JoinSplit descriptions are unavailable or indistinguishable")
    return tuple(selected)


def _original_cases(first: Json, second: Json) -> list[Json]:
    branch = 0x5BA81B19
    # These are supplied calculation contexts, not historical prevout or
    # script-execution evidence. Keep both actual JoinSplit occurrences.
    selected = [
        (first, 0, no_input(branch, 1)),
        (second, 1, transparent(branch, 1, 0, b"\x51\xab\x4f", 123_456)),
        (second, 2, no_input(branch, 1)),
        (second, 3, no_input(branch, 1)),
    ]
    output = []
    for fixed_case, index, context in selected:
        original = fixed_case["postChecks"]["digestDomains"]["transactions"][index]
        start, stop = original["span"]
        tx = fixed_case["raw"][start:stop]
        if tx.hex() != original["preimageHex"]:
            _fail("original transaction bytes differ from the selected block extent")
        parsed = parse_transaction(tx)
        if bool(parsed.join_splits) != (index in (2, 3)) or (index == 1 and not parsed.inputs):
            _fail("the pinned Overwinter original-transaction shape changed")
        output.append(_case(f"signature-{fixed_case['id']}-tx{index}", "original-v3-block-contexts", tx, context,
                            provenance={"kind": "original-zebra-v3-block-with-synthetic-raw-context",
                                        "original": fixed_case["provenance"],
                                        "transactionIndex": index, "span": [start, stop],
                                        "contextDisposition": "Synthetic raw-helper context only; no historical spent-output or authorization claim."},
                            block=fixed_case["raw"], tx_index=index, span=[start, stop]))
    return output


def portable_vector_rows(document: object) -> list[tuple[str, bytes, Json, str]]:
    """Check the semantic inventory of the upstream-compatible JSON export."""
    if not isinstance(document, list) or document[:2] != [_PORTABLE_PROVENANCE, [_PORTABLE_COLUMNS]]:
        _fail("portable corpus header differs from the upstream JSON schema")
    naming = {(mode, 25): label for mode, label in _PORTABLE_MODES.items()} | {
        (1, length): f"script-{length}" for length in _PORTABLE_BOUNDARIES}
    seen = set()
    common = set()
    mode_scripts = set()
    decoded: list[tuple[str, bytes, Json, str]] = []
    for row in document[2:]:
        if not isinstance(row, list) or len(row) != 7:
            _fail("portable corpus needs seven fields per row")
        tx, script, index, mode, amount, branch, literal = row
        if not all(isinstance(value, str) and re.fullmatch(r"(?:[0-9a-f]{2})*", value)
                   for value in (tx, script, literal)) or len(literal) != 64:
            _fail("portable transaction, raw script or raw32 digest is not lowercase wire hex")
        if (any(type(value) is not int for value in (index, mode, amount, branch))
                or not 0 <= amount <= _MAX_MONEY or branch != 0x5BA81B19):
            _fail("portable context requires an Overwinter branch and typed nonnegative amount")
        script_bytes = bytes.fromhex(script)
        key = (mode, len(script_bytes))
        if key not in naming or key in seen:
            _fail(f"invalid or duplicate portable mode/script-length case: {key}")
        seen.add(key)
        common.add((tx, index, amount))
        if key[1] == 25:
            mode_scripts.add(script_bytes)
        decoded.append((f"zip143-portable-{naming[key]}", bytes.fromhex(tx),
                        transparent(branch, mode, index, script_bytes, amount), literal))
    if seen != naming.keys():
        _fail(f"portable mode/script-length inventory is incomplete: {sorted(naming.keys() - seen)}")
    if len(common) != 1 or len(mode_scripts) != 1:
        _fail("portable cases do not share an asymmetric transaction, target and six-mode script")
    _, raw, context, _ = decoded[0]
    tx = parse_transaction(raw)
    index = context["target"]["index"]
    if not (0 < index < min(len(tx.inputs), len(tx.outputs)) and not tx.join_splits):
        _fail("portable SINGLE needs a nonzero in-range input and output on a transparent-only transaction")
    output_values = [int.from_bytes(item.wire[:8], "little", signed=True) for item in tx.outputs]
    if (any(item.outpoint == bytes(32) + b"\xff" * 4 for item in tx.inputs)
            or len({item.outpoint for item in tx.inputs}) != len(tx.inputs)
            or len({item.sequence for item in tx.inputs}) != len(tx.inputs)
            or len({item.wire[8:] for item in tx.outputs}) != len(tx.outputs)
            or len(set(output_values)) != len(tx.outputs)
            or not all(0 <= value <= _MAX_MONEY for value in output_values)):
        _fail("portable inputs, sequences and nonnegative outputs are not independently distinguishable")
    return decoded


def _portable_cases(root: Path, header: bytes) -> list[Json]:
    exported = (root / PORTABLE_VECTOR).read_bytes()
    if hashlib.sha256(exported).hexdigest() != PORTABLE_VECTOR_SHA256:
        _fail("portable ZIP 143 export differs from the reviewed generator output")
    provenance = {
        "kind": "synthetic-portable-zip143-contribution",
        "upstreamBase": PORTABLE_UPSTREAM_BASE,
        "generator": "zcash_test_vectors/zip_0143_edge_cases.py",
        "generatorSha256": PORTABLE_GENERATOR_SHA256,
        "export": PORTABLE_VECTOR.as_posix(),
        "exportSha256": PORTABLE_VECTOR_SHA256,
    }
    results = []
    for identifier, raw, context, literal in portable_vector_rows(json.loads(exported)):
        case = _case(identifier, PORTABLE_FAMILY, raw, context, provenance=provenance,
                     literal=literal, block=_wrapper(header, raw))
        target = context["target"]
        script = bytes.fromhex(target["scriptCode"])
        if len(script) in _PORTABLE_BOUNDARIES:
            preimage = bytes.fromhex(case["expected"]["final"]["input"])
            encoded = _PORTABLE_BOUNDARIES[len(script)] + script
            script_start = 148 + 36  # fixed ZIP 143 fields, then the selected outpoint
            if preimage[script_start:script_start + len(encoded)] != encoded:
                _fail(f"{identifier}: independently built final message has the wrong CompactSize prefix")
        results.append(case)
    return results


def qualification_cases(root: Path) -> list[Json]:
    """All positive final-digest cases, including the 256-tag sweep."""
    originals = [item for item in v3_cases.cases(root) if item["id"].startswith("original-overwinter-")]
    if [item["id"] for item in originals] != ["original-overwinter-347500", "original-overwinter-347501"]:
        _fail("v3_cases no longer provides the two canonical original frames")
    first, second = originals
    header = first["raw"][:first["postChecks"]["block"]["headerSpan"][1]]
    descriptions = _source_joinsplits(second)
    literals = []
    for vector in zebra_vectors(root):
        literals.append(_case(vector["id"], vector["family"], vector["tx"], vector["context"],
                              literal=vector["literalDigest"], provenance=vector["provenance"],
                              block=_wrapper(header, vector["tx"])))
    return [*literals, *_mode_cases(header, descriptions), *_raw_tag_sweep(header, descriptions),
            *_edge_cases(header, descriptions), *_joinsplit_cases(header, descriptions), *_original_cases(first, second),
            *_portable_cases(root, header)]


def primitive_cases() -> list[Json]:
    """Concrete personalized BLAKE2b cases, including BLAKE block boundaries."""
    messages = {"empty": b"", "127": bytes(range(127)), "128": bytes(range(128)),
                "129": bytes(index & 0xFF for index in range(129))}
    rows = []
    for stage, person in {**PERSONALIZATIONS, "final": FINAL_PREFIX + (0x10203040).to_bytes(4, "little")}.items():
        for label, message in messages.items():
            identifier = f"primitive-{stage}-{label}"
            digest = PRIMITIVE_KATS[identifier]
            if _hash(person, message).hex() != digest:
                _fail(f"{identifier}: stored independent BLAKE2b known answer changed")
            rows.append({"id": identifier, "family": "blake2b256-primitives",
                         "personalization": person.hex(), "input": message.hex(), "digest": digest,
                         "provenance": "Fixed hashlib BLAKE2b-256 known answer, independently retained as a literal"})
    if set(PRIMITIVE_KATS) != {item["id"] for item in rows}:
        _fail("primitive known-answer inventory differs from constructed messages")
    return rows


def typed_refusals() -> list[Json]:
    """Requests that must be refused before returning a digest."""
    raw = _asymmetric_transaction()
    return [
        {"id": "bad-transparent-index", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": transparent(0x5BA81B19, 1, 9, b"", 0), "kind": "context", "code": "inputIndex"},
        {"id": "amount-above-i64", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": {"branchId": 0x5BA81B19, "rawHashType": 1,
                     "target": {"kind": "transparent", "index": 0, "scriptCode": "", "amount": MAX_I64 + 1}},
         "kind": "context", "code": "amountRange"},
        {"id": "amount-below-i64", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": {"branchId": 0x5BA81B19, "rawHashType": 1,
                     "target": {"kind": "transparent", "index": 0, "scriptCode": "", "amount": MIN_I64 - 1}},
         "kind": "context", "code": "amountRange"},
        {"id": "wrong-version", "family": "signature-digest-typed-refusals", "raw": bytes((4, 0, 0, 128)) + raw[4:],
         "context": no_input(0x5BA81B19, 1), "kind": "wire", "code": "unsupported"},
        {"id": "wrong-group", "family": "signature-digest-typed-refusals",
         "raw": raw[:4] + (V3_GROUP ^ 1).to_bytes(4, "little") + raw[8:],
         "context": no_input(0x5BA81B19, 1), "kind": "wire", "code": "unsupported"},
        {"id": "trailing-byte", "family": "signature-digest-typed-refusals", "raw": raw + b"\x00",
         "context": no_input(0x5BA81B19, 1), "kind": "wire", "code": "malformed"},
    ]


def _mutant(raw: bytes, context: Json, kind: str) -> str:
    """Purposely wrong constructions used only by local comparison controls."""
    tx = parse_transaction(raw)
    baseline = reference(raw, context)
    if kind == "raw-normalization":
        changed = {**context, "rawHashType": context["rawHashType"] & 0xFF}
        return reference(raw, changed)["digest"]
    if kind == "zero-empty":
        # Incorrectly replace the active H(empty) prevout with zero in the final preimage.
        final = bytes.fromhex(baseline["final"]["input"])
        active = next(item for item in baseline["components"] if item["stage"] == "prevouts")
        return _hash(bytes.fromhex(baseline["final"]["personalization"]),
                     final.replace(bytes.fromhex(active["digest"]), ZERO32, 1)).hex()
    def replace_component(stage: str, message: bytes) -> str:
        component = next(item for item in baseline["components"] if item["stage"] == stage)
        digest = _hash(PERSONALIZATIONS[stage], message)
        final = bytes.fromhex(baseline["final"]["input"]).replace(bytes.fromhex(component["digest"]), digest, 1)
        return _hash(bytes.fromhex(baseline["final"]["personalization"]), final).hex()

    if kind == "omit-joinsplit-pubkey":
        if not tx.join_splits:
            _fail("JoinSplit mutant requires JoinSplits")
        return replace_component("joinSplits", b"".join(tx.join_splits))
    if kind == "include-joinsplit-signature":
        return replace_component("joinSplits", b"".join(tx.join_splits) + (tx.join_split_pubkey or b"")
                                 + (tx.join_split_signature or b""))
    if kind == "vector-count":
        return replace_component("prevouts", compact(len(tx.inputs)) + b"".join(item.outpoint for item in tx.inputs))
    if kind == "include-script-sig":
        return replace_component("prevouts", b"".join(
            item.outpoint + compact(len(item.script_sig)) + item.script_sig + item.sequence for item in tx.inputs))
    if kind == "single-all-outputs":
        return replace_component("outputs", b"".join(item.wire for item in tx.outputs))
    if kind == "branch-big-endian":
        return _hash(FINAL_PREFIX + context["branchId"].to_bytes(4, "big"),
                     bytes.fromhex(baseline["final"]["input"])).hex()
    if kind == "component-order":
        hashes = [bytes.fromhex(next(item["digest"] for item in baseline["components"] if item["stage"] == stage))
                  for stage in ("prevouts", "sequence", "outputs", "joinSplits")]
        final = bytes.fromhex(baseline["final"]["input"])
        start = 8
        wrong = final[:start] + b"".join(reversed(hashes)) + final[start + 128:]
        return _hash(bytes.fromhex(baseline["final"]["personalization"]), wrong).hex()
    if kind == "reverse-digest":
        return bytes.fromhex(baseline["digest"])[::-1].hex()
    raise AssertionError(kind)


def wrong_digest_constructions(cases: list[Json]) -> list[Json]:
    """Distinguish incorrect ZIP 143 constructions without judging an observation."""
    asym = next(item for item in cases if item["id"] == "upper-word-80000001")
    empty = next(item for item in cases if item["id"] == "empty-enabled-components")
    joins = next(item for item in cases if item["id"] == "mode-all")
    single = next(item for item in cases if item["id"] == "single-selected-output")
    controls = []
    for identifier, case, mutant in (
        ("raw-bit-normalization", asym, "raw-normalization"),
        ("zero-for-active-empty", empty, "zero-empty"),
        ("omit-joinsplit-public-key", joins, "omit-joinsplit-pubkey"),
        ("include-joinsplit-signature", joins, "include-joinsplit-signature"),
        ("accidental-vector-count", joins, "vector-count"),
        ("include-transparent-script-sig", joins, "include-script-sig"),
        ("incorrect-single-all-outputs", single, "single-all-outputs"),
        ("wrong-component-order", joins, "component-order"),
        ("wrong-branch-endianness", joins, "branch-big-endian"),
        ("digest-byte-reversal", joins, "reverse-digest"),
    ):
        digest = _mutant(case["tx"], case["context"], mutant)
        if digest == case["expected"]["digest"]:
            _fail(f"{identifier}: intentional independent control collided")
        controls.append({"id": identifier, "case": case["id"], "candidateDigest": digest,
                         "expectedDigest": case["expected"]["digest"], "outcome": "distinctFromReference"})
    return controls


def static_check(root: Path) -> None:
    vectors = zebra_vectors(root)
    if len(vectors) != 10:
        _fail("literal vector count changed")
    cases = qualification_cases(root)
    by_id = {item["id"]: item for item in cases}
    sweep = [item for item in cases if item["family"] == "zip143-all-raw-byte-tags"]
    if {item["context"]["rawHashType"] for item in sweep} != set(range(256)):
        _fail("raw-byte sweep is incomplete")
    if not all(reference(item["tx"], item["context"])["digest"] == item["expected"]["digest"] for item in cases):
        _fail("stored reference result is not reproducible")
    primitives = primitive_cases()
    if len(primitives) != 20 or len({item["id"] for item in primitives}) != len(primitives):
        _fail("primitive known-answer inventory is incomplete or duplicated")
    if (by_id["empty-enabled-components"]["expected"]["lengths"]["final"],
            by_id["script-empty"]["expected"]["lengths"]["final"],
            by_id["script-252-literal"]["expected"]["lengths"]["final"],
            by_id["script-253-literal"]["expected"]["lengths"]["final"]) != (148, 197, 449, 452):
        _fail("ZIP 143 final-message lengths differ from exact CompactSize construction")
    enabled = by_id["empty-enabled-components"]["expected"]["components"]
    disabled = by_id["empty-disabled-components"]["expected"]["components"]
    if [item["stage"] for item in enabled] != ["prevouts", "sequence", "outputs"] or disabled:
        _fail("empty enabled and disabled component selection differs")
    if any(item["digest"] == ZERO32.hex() for item in enabled):
        _fail("enabled empty component was replaced by literal zero")
    first_branch, second_branch = by_id["branch-le-01020304"], by_id["branch-le-04030201"]
    if (first_branch["expected"]["final"]["personalization"],
            second_branch["expected"]["final"]["personalization"]) != (
                (FINAL_PREFIX + bytes.fromhex("04030201")).hex(),
                (FINAL_PREFIX + bytes.fromhex("01020304")).hex()):
        _fail("final personalization does not retain little-endian branch bytes")
    upper = by_id["upper-word-80000001"]["expected"]
    if bytes.fromhex(upper["final"]["input"])[144:148] != (0x80000001).to_bytes(4, "little"):
        _fail("full raw hash-type word is not retained at its final-message offset")


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    """The selected native/block inputs and both literal vector sources."""
    return [*v3_cases.input_identities(root, assets, archives), identity(root / V3_VECTOR), identity(root / PORTABLE_VECTOR)]
