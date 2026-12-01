"""Independent ZIP 243 parsing, transcripts, and qualification fixtures.

This module parses V4 transaction bytes and constructs ZIP 243 messages without
using a Lean codec, staged digest builder, or native transaction serializer.
Synthetic transactions use only the standard V4 wire encoding below; opaque
shielded bytes are deterministic fixtures, not proofs or signatures.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Iterable

import upgrade_identities
import v4_cases as inventory
from observations import identity


Json = dict[str, Any]
V4_WORD = 0x80000004
V4_GROUP = 0x892F2085
MAX_U32 = (1 << 32) - 1
MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1
MAX_MONEY = 21_000_000 * 100_000_000
ZERO32 = b"\x00" * 32
SPEND_BYTES = 384
SPEND_HASH_BYTES = 320
SAPLING_OUTPUT_BYTES = 948
V4_JOINSPLIT_BYTES = 1698
HEADER_FIXED_BYTES = 140
VECTOR = Path("vendor/zebra/zebra-test/src/zip0243.rs")
VECTOR_SHA256 = "ac32f3f7a2673eaee37a618ca14dbd2d144f06376933c96407a9b8b8b152e141"
BRANCH_REGISTRY = Path("lean/Zcash/Network/Public.lean")
SOURCE_BLOCK = Path("vendor/zebra/zebra-test/src/vectors/block-main-0-419-202.txt")
PORTABLE_VECTOR = Path("fixtures/zip243/zip_0243_edge_cases.json")
PORTABLE_VECTOR_SHA256 = "e03bab5d7b61f25c508734bb4e449948048b81c7e8c4d7fda5b1eef8cd0a5bb5"
PORTABLE_UPSTREAM_BASE = "78321beacb0e0477e33cd002b56585a107c2708c"
PORTABLE_FAMILY = "v4-portable-vectors"
RAW_NO_INPUT_FAMILY = "v4-raw-no-input-hash-types"
PERSONALIZATIONS = {
    "prevouts": b"ZcashPrevoutHash",
    "sequence": b"ZcashSequencHash",
    "outputs": b"ZcashOutputsHash",
    "joinSplits": b"ZcashJSplitsHash",
    "saplingSpends": b"ZcashSSpendsHash",
    "saplingOutputs": b"ZcashSOutputHash",
}
FINAL_PREFIX = b"ZcashSigHash"
COMPONENT_ORDER = tuple(PERSONALIZATIONS)

# Keep wider raw contexts visible when Zebra's typed reader or signing API
# cannot represent them. Its raw byte path requires a transparent target.
FAMILY_METADATA: Json = {
    "zebra-zip243-literal": {"domain": "ordinary"},
    PORTABLE_FAMILY: {"domain": "ordinary"},
    "v4-canonical-modes": {"domain": "ordinary"},
    "v4-raw-hash-types": {"domain": "broad-raw", "zebra": "raw-u8"},
    "v4-upper-word-tags": {"domain": "broad-raw", "zebra": "raw-u8-only"},
    "v4-single": {"domain": "ordinary"},
    "v4-sapling-structure": {"domain": "ordinary"},
    "v4-signed-balance": {"domain": "broad-raw", "zebra": "typed-reader-range"},
    "v4-signed-spent-amounts": {"domain": "broad-raw", "zebra": "nonnegative-money-range"},
    "v4-absent-sapling-balance": {"domain": "broad-raw", "zebra": "typed-reader-source"},
    "v4-included-fields": {"domain": "ordinary"},
    "v4-excluded-signatures": {"domain": "ordinary"},
    "v4-joinsplits": {"domain": "ordinary"},
    "v4-scripts": {"domain": "ordinary"},
    "v4-transaction-wide": {"domain": "ordinary"},
    RAW_NO_INPUT_FAMILY: {"domain": "broad-raw", "zebra": "all-only-without-target"},
    "v4-source-context": {"domain": "ordinary"},
    "v4-epochs": {"domain": "ordinary"},
    "v4-published-source-discrepancy": {"domain": "native-negative", "zebra": "branch-refusal"},
}


class ReferenceError(ValueError):
    """A precise failure in the independent parser or supplied raw context."""


def _fail(detail: str) -> None:
    raise ReferenceError(f"ZIP 243 fixture: {detail}")


def compact(value: int) -> bytes:
    if type(value) is not int or not 0 <= value <= (1 << 64) - 1:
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
class TransparentInput:
    outpoint: bytes
    script_sig: bytes
    sequence: bytes
    start: int
    script_start: int


@dataclass(frozen=True)
class TransparentOutput:
    wire: bytes
    start: int


@dataclass(frozen=True)
class Transaction:
    raw: bytes
    start: int
    stop: int
    version: bytes
    group: bytes
    inputs: tuple[TransparentInput, ...]
    outputs: tuple[TransparentOutput, ...]
    lock_time: bytes
    expiry_height: bytes
    balance: bytes
    spends: tuple[bytes, ...]
    spend_starts: tuple[int, ...]
    sapling_outputs: tuple[bytes, ...]
    sapling_output_starts: tuple[int, ...]
    join_splits: tuple[bytes, ...]
    join_split_starts: tuple[int, ...]
    join_split_pubkey: bytes | None
    join_split_signature: bytes | None
    join_split_authorization_start: int | None
    binding_signature: bytes | None
    binding_signature_start: int | None


def _parse_at(raw: bytes, start: int = 0) -> Transaction:
    at = start
    version, at = _take(raw, at, 4, "V4 version")
    if int.from_bytes(version, "little") != V4_WORD:
        _fail("transaction is not flagged V4")
    group, at = _take(raw, at, 4, "V4 version group")
    if int.from_bytes(group, "little") != V4_GROUP:
        _fail("transaction has a non-Sapling group")

    count, at = _read_compact(raw, at, "transparent input count")
    inputs: list[TransparentInput] = []
    for index in range(count):
        item_start = at
        outpoint, at = _take(raw, at, 36, f"input {index} outpoint")
        script_length, at = _read_compact(raw, at, f"input {index} script")
        script_start = at
        script, at = _take(raw, at, script_length, f"input {index} script")
        sequence, at = _take(raw, at, 4, f"input {index} sequence")
        inputs.append(TransparentInput(outpoint, script, sequence, item_start, script_start))

    count, at = _read_compact(raw, at, "transparent output count")
    outputs: list[TransparentOutput] = []
    for index in range(count):
        item_start = at
        _, at = _take(raw, at, 8, f"output {index} amount")
        script_length, at = _read_compact(raw, at, f"output {index} script")
        _, at = _take(raw, at, script_length, f"output {index} script")
        outputs.append(TransparentOutput(raw[item_start:at], item_start))

    lock_time, at = _take(raw, at, 4, "lock time")
    expiry_height, at = _take(raw, at, 4, "expiry height")
    balance, at = _take(raw, at, 8, "Sapling value balance")

    count, at = _read_compact(raw, at, "Sapling spend count")
    spends: list[bytes] = []
    spend_starts: list[int] = []
    for index in range(count):
        item_start = at
        item, at = _take(raw, at, SPEND_BYTES, f"Sapling spend {index}")
        spends.append(item)
        spend_starts.append(item_start)

    count, at = _read_compact(raw, at, "Sapling output count")
    sapling_outputs: list[bytes] = []
    sapling_output_starts: list[int] = []
    for index in range(count):
        item_start = at
        item, at = _take(raw, at, SAPLING_OUTPUT_BYTES, f"Sapling output {index}")
        sapling_outputs.append(item)
        sapling_output_starts.append(item_start)

    count, at = _read_compact(raw, at, "JoinSplit count")
    join_splits: list[bytes] = []
    join_split_starts: list[int] = []
    for index in range(count):
        item_start = at
        item, at = _take(raw, at, V4_JOINSPLIT_BYTES, f"V4 JoinSplit {index}")
        join_splits.append(item)
        join_split_starts.append(item_start)

    authorization_start = None
    join_split_pubkey = join_split_signature = None
    if join_splits:
        authorization_start = at
        join_split_pubkey, at = _take(raw, at, 32, "JoinSplit public key")
        join_split_signature, at = _take(raw, at, 64, "JoinSplit signature")

    binding_start = None
    binding_signature = None
    if spends or sapling_outputs:
        binding_start = at
        binding_signature, at = _take(raw, at, 64, "Sapling binding signature")

    return Transaction(raw[start:at], start, at, version, group, tuple(inputs), tuple(outputs), lock_time,
                       expiry_height, balance, tuple(spends), tuple(spend_starts), tuple(sapling_outputs),
                       tuple(sapling_output_starts), tuple(join_splits), tuple(join_split_starts),
                       join_split_pubkey, join_split_signature, authorization_start, binding_signature, binding_start)


def parse_transaction(raw: bytes) -> Transaction:
    """Parse exactly one native-wire V4 transaction, refusing trailing bytes."""
    tx = _parse_at(raw)
    if tx.stop != len(raw):
        _fail("trailing transaction bytes")
    return tx


def _hash(personalization: bytes, message: bytes) -> bytes:
    if len(personalization) != 16:
        _fail("BLAKE2b personalization does not have 16 bytes")
    return hashlib.blake2b(message, digest_size=32, person=personalization).digest()


def _context(branch: int, raw_hash_type: int, target: Json) -> Json:
    if type(branch) is not int or not 0 <= branch <= MAX_U32:
        _fail("fixture branch ID is outside UInt32")
    if type(raw_hash_type) is not int or not 0 <= raw_hash_type <= MAX_U32:
        _fail("fixture raw hash type is outside UInt32")
    if target == {"kind": "none"}:
        return {"branchId": branch, "rawHashType": raw_hash_type, "target": target}
    if not isinstance(target, dict) or set(target) != {"kind", "index", "scriptCode", "amount"}:
        _fail("fixture target shape is invalid")
    if target.get("kind") != "transparent" or type(target["index"]) is not int or target["index"] < 0:
        _fail("fixture transparent index is not a natural")
    if not isinstance(target["scriptCode"], str):
        _fail("fixture script code is not hex")
    try:
        bytes.fromhex(target["scriptCode"])
    except ValueError as error:
        raise ReferenceError("ZIP 243 fixture: fixture script code is not hex") from error
    if type(target["amount"]) is not int or not MIN_I64 <= target["amount"] <= MAX_I64:
        _fail("fixture transparent amount is outside Int64")
    return {"branchId": branch, "rawHashType": raw_hash_type, "target": target}


def no_input(branch: int, raw_hash_type: int) -> Json:
    return _context(branch, raw_hash_type, {"kind": "none"})


def transparent(branch: int, raw_hash_type: int, index: int, script_code: bytes, amount: int) -> Json:
    return _context(branch, raw_hash_type, {
        "kind": "transparent", "index": index, "scriptCode": script_code.hex(), "amount": amount,
    })


def _target(context: Json, tx: Transaction) -> tuple[TransparentInput | None, bytes, int]:
    target = context.get("target")
    if target == {"kind": "none"}:
        return None, b"", 0
    if not isinstance(target, dict) or set(target) != {"kind", "index", "scriptCode", "amount"}:
        _fail("context target shape is invalid")
    if target.get("kind") != "transparent":
        _fail("context target kind is invalid")
    index = target["index"]
    if type(index) is not int or index < 0 or index >= len(tx.inputs):
        _fail("inputIndex")
    script_hex = target["scriptCode"]
    if not isinstance(script_hex, str):
        _fail("scriptLength")
    try:
        script = bytes.fromhex(script_hex)
    except ValueError as error:
        raise ReferenceError("ZIP 243 fixture: scriptLength") from error
    if len(script) > (1 << 64) - 1:
        _fail("scriptLength")
    amount = target["amount"]
    if type(amount) is not int or not MIN_I64 <= amount <= MAX_I64:
        _fail("amountRange")
    return tx.inputs[index], script, index


def reference(raw: bytes, context: Json) -> Json:
    """Return the exact ZIP 243 component and final BLAKE2b transcript."""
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
    components: list[Json] = []

    def component(stage: str, enabled: bool, message: bytes) -> bytes:
        if not enabled:
            return ZERO32
        person = PERSONALIZATIONS[stage]
        digest = _hash(person, message)
        components.append({"stage": stage, "index": selected_index, "personalization": person.hex(),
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
    joins = component("joinSplits", bool(tx.join_splits),
                      b"".join(tx.join_splits) + (tx.join_split_pubkey or b""))
    spends = component("saplingSpends", bool(tx.spends), b"".join(item[:SPEND_HASH_BYTES] for item in tx.spends))
    sapling_outputs = component("saplingOutputs", bool(tx.sapling_outputs), b"".join(tx.sapling_outputs))
    final_person = FINAL_PREFIX + branch.to_bytes(4, "little")
    final = (tx.version + tx.group + prevouts + sequence + outputs + joins + spends + sapling_outputs
             + tx.lock_time + tx.expiry_height + tx.balance + raw_type.to_bytes(4, "little"))
    if selected is not None:
        final += (selected.outpoint + compact(len(script)) + script
                  + context["target"]["amount"].to_bytes(8, "little", signed=True) + selected.sequence)
    digest = _hash(final_person, final)
    final_entry = {"stage": "final", "index": selected_index, "personalization": final_person.hex(),
                   "input": final.hex(), "digest": digest.hex()}
    return {"digest": digest.hex(), "components": components, "final": final_entry}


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
    if re.sub(r"0x[0-9a-fA-F]{2}|[\s,]", "", match.group(1)):
        _fail(f"Zebra vector {name} has nonliteral bytes")
    return bytes(int(item, 16) for item in tokens)


def _rust_integer(block: str, name: str) -> int:
    match = re.search(rf"\b{name}:\s*(-?(?:0x[0-9a-fA-F]+|\d+))\s*,", block)
    if match is None:
        _fail(f"Zebra vector omits {name}")
    return int(match.group(1), 0)


def zebra_vectors(root: Path) -> list[Json]:
    """Read all ten literal vectors from the selected Zebra source unchanged."""
    path = root / VECTOR
    text = path.read_text(encoding="utf-8")
    if hashlib.sha256(text.encode()).hexdigest() != VECTOR_SHA256:
        _fail("pinned Zebra ZIP 243 vector file digest differs")
    vectors: list[Json] = []
    for number, block in enumerate(block for block in _rust_blocks(text) if "tx: vec![" in block):
        transparent_input = re.search(r"\btransparent_input:\s*(None|Some\((\d+)\))\s*,", block)
        if transparent_input is None:
            _fail("Zebra vector omits transparent input")
        branch, raw_type = _rust_integer(block, "consensus_branch_id"), _rust_integer(block, "hash_type")
        context = (no_input(branch, raw_type) if transparent_input.group(1) == "None" else transparent(
            branch, raw_type, int(transparent_input.group(2)), _rust_bytes(block, "script_code"),
            _rust_integer(block, "amount")))
        vectors.append({"id": f"zebra-zip243-literal-{number:02d}", "family": "zebra-zip243-literal",
                        "tx": _rust_bytes(block, "tx"), "context": context,
                        "literalDigest": _rust_bytes(block, "sighash").hex(),
                        "provenance": {"kind": "literal-zebra-zip0243-rust", "vector": number,
                                       "revision": inventory.ZEBRA_PIN, "path": VECTOR.as_posix(),
                                       "sha256": VECTOR_SHA256}})
    if len(vectors) != 10:
        _fail(f"pinned Zebra ZIP 243 source yielded {len(vectors)} rather than ten vectors")
    return vectors


def portable_vector_rows(root: Path) -> list[tuple[str, bytes, Json, str]]:
    """Load the nine appended, source-pinned, reader-compatible ZIP 243 rows."""
    encoded = (root / PORTABLE_VECTOR).read_bytes()
    if hashlib.sha256(encoded).hexdigest() != PORTABLE_VECTOR_SHA256:
        _fail("portable ZIP 243 export differs from the selected generator output")
    try:
        document = json.loads(encoded)
    except json.JSONDecodeError as error:
        raise ReferenceError("ZIP 243 fixture: portable ZIP 243 export is not JSON") from error
    header = [
        ["From https://github.com/zcash/zcash-test-vectors/blob/master/zcash_test_vectors/zip_0243.py"],
        ["tx, script_code, transparent_input, hash_type, amount, consensus_branch_id, sighash"],
    ]
    if not isinstance(document, list) or document[:2] != header or len(document) != 11:
        _fail("portable ZIP 243 export header or nine-row inventory differs")
    labels = ("all", "all-acp", "none", "none-acp", "single", "single-acp", "alternate-branch",
              "empty-script", "no-input")
    expected_types = (1, 0x81, 2, 0x82, 3, 0x83, 1, 0x83, 1)
    rows: list[tuple[str, bytes, Json, str]] = []
    for number, (label, expected_type, row) in enumerate(zip(labels, expected_types, document[2:], strict=True)):
        if not isinstance(row, list) or len(row) != 7:
            _fail(f"portable ZIP 243 row {number} does not have seven columns")
        tx_hex, script_hex, target_index, raw_type, amount, branch, digest = row
        if (not all(isinstance(value, str) and re.fullmatch(r"(?:[0-9a-f]{2})*", value)
                    for value in (tx_hex, script_hex, digest)) or len(digest) != 64):
            _fail(f"portable ZIP 243 row {number} has noncanonical wire hex")
        if (type(target_index) is not int or target_index < -1 or type(raw_type) is not int
                or raw_type != expected_type or type(amount) is not int
                or not MIN_I64 <= amount <= MAX_I64 or type(branch) is not int or not 0 <= branch <= MAX_U32):
            _fail(f"portable ZIP 243 row {number} has an invalid scalar context")
        context = no_input(branch, raw_type) if target_index == -1 else transparent(
            branch, raw_type, target_index, bytes.fromhex(script_hex), amount)
        rows.append((f"zip243-portable-{label}", bytes.fromhex(tx_hex), context, digest))
    if rows[-1][2]["target"] != {"kind": "none"} or any(
            row[2]["target"]["kind"] != "transparent" for row in rows[:-1]):
        _fail("portable ZIP 243 transparent/no-input inventory differs")
    return rows


def _portable_literal_cases(root: Path, header: bytes) -> list[Json]:
    provenance = {
        "kind": "literal-portable-zip243-export",
        "upstreamBase": PORTABLE_UPSTREAM_BASE,
        "generator": "zcash_test_vectors/zip_0243.py",
        "export": PORTABLE_VECTOR.as_posix(),
        "exportSha256": PORTABLE_VECTOR_SHA256,
        "appendedRows": 9,
    }
    return [_case(identifier, PORTABLE_FAMILY, raw, context, header=header, literal=literal,
                  provenance=provenance)
            for identifier, raw, context, literal in portable_vector_rows(root)]


def _input(seed: int, index: int, script_sig: bytes, sequence: int) -> bytes:
    if not 0 <= index <= MAX_U32 or not 0 <= sequence <= MAX_U32:
        _fail("synthetic transparent input scalar is outside UInt32")
    return bytes((seed & 0xFF,)) * 32 + index.to_bytes(4, "little") + compact(len(script_sig)) + script_sig + sequence.to_bytes(4, "little")


def _output(amount: int, script: bytes) -> bytes:
    if type(amount) is not int or not MIN_I64 <= amount <= MAX_I64:
        _fail("synthetic transparent output amount is outside Int64")
    return amount.to_bytes(8, "little", signed=True) + compact(len(script)) + script


def _opaque(seed: int, width: int) -> bytes:
    return bytes((seed + offset * 29) & 0xFF for offset in range(width))


def _spend(seed: int) -> bytes:
    return _opaque(seed, SPEND_BYTES)


def _sapling_output(seed: int) -> bytes:
    return _opaque(seed, SAPLING_OUTPUT_BYTES)


def _joinsplit(seed: int) -> bytes:
    return _opaque(seed, V4_JOINSPLIT_BYTES)


def _transaction(inputs: Iterable[bytes], outputs: Iterable[bytes], *, lock: int = 0x10203040,
                 expiry: int = 0xA1B2C3D4, balance: int = 0, spends: Iterable[bytes] = (),
                 sapling_outputs: Iterable[bytes] = (), joins: Iterable[bytes] = (),
                 join_authorization: bytes | None = None, binding_signature: bytes | None = None) -> bytes:
    input_items, output_items = list(inputs), list(outputs)
    spend_items, sapling_output_items, join_items = list(spends), list(sapling_outputs), list(joins)
    if not 0 <= lock <= MAX_U32 or not 0 <= expiry <= MAX_U32:
        _fail("synthetic V4 UInt32 field outside range")
    if type(balance) is not int or not MIN_I64 <= balance <= MAX_I64:
        _fail("synthetic V4 balance is outside Int64")
    if any(len(item) != SPEND_BYTES for item in spend_items):
        _fail("synthetic Sapling spend width differs")
    if any(len(item) != SAPLING_OUTPUT_BYTES for item in sapling_output_items):
        _fail("synthetic Sapling output width differs")
    if any(len(item) != V4_JOINSPLIT_BYTES for item in join_items):
        _fail("synthetic V4 JoinSplit width differs")
    if bool(join_items) != (join_authorization is not None) or (join_authorization is not None and len(join_authorization) != 96):
        _fail("synthetic V4 JoinSplit authorization has the wrong presence or width")
    if bool(spend_items or sapling_output_items) != (binding_signature is not None) or (
            binding_signature is not None and len(binding_signature) != 64):
        _fail("synthetic V4 binding signature has the wrong presence or width")
    return (V4_WORD.to_bytes(4, "little") + V4_GROUP.to_bytes(4, "little") + compact(len(input_items))
            + b"".join(input_items) + compact(len(output_items)) + b"".join(output_items)
            + lock.to_bytes(4, "little") + expiry.to_bytes(4, "little")
            + balance.to_bytes(8, "little", signed=True) + compact(len(spend_items)) + b"".join(spend_items)
            + compact(len(sapling_output_items)) + b"".join(sapling_output_items)
            + compact(len(join_items)) + b"".join(join_items) + (join_authorization or b"")
            + (binding_signature or b""))


def _asymmetric_transaction(*, outputs: Iterable[bytes] | None = None, balance: int = -37,
                             spends: Iterable[bytes] | None = None,
                             sapling_outputs: Iterable[bytes] | None = None,
                             joins: Iterable[bytes] | None = None) -> bytes:
    spend_items = list(spends) if spends is not None else [_spend(0x31), _spend(0x57)]
    sapling_items = list(sapling_outputs) if sapling_outputs is not None else [_sapling_output(0x73), _sapling_output(0xA1)]
    join_items = list(joins) if joins is not None else [_joinsplit(0xC7)]
    return _transaction(
        [_input(0x11, 0x01020304, b"\x51\xab\x4f", 0x11223344),
         _input(0x22, 0xA0B0C0D0, b"\x52\xac", 0x55667788)],
        list(outputs) if outputs is not None else [_output(1_234_567, b"\x51\x6a\x00"),
                                                    _output(2_345_678, b"\x6a\x01\x7f"),
                                                    _output(9_876_543, b"\x53\x87")],
        lock=0xCAFEBABE, expiry=0xDEADBEEF, balance=balance, spends=spend_items, sapling_outputs=sapling_items,
        joins=join_items, join_authorization=_opaque(0xD3, 96) if join_items else None,
        binding_signature=_opaque(0xE9, 64) if spend_items or sapling_items else None)


def _parse_block(raw: bytes) -> tuple[bytes, list[Transaction]]:
    if len(raw) < HEADER_FIXED_BYTES:
        _fail("truncated block header")
    solution_length, at = _read_compact(raw, HEADER_FIXED_BYTES, "Equihash solution")
    _, at = _take(raw, at, solution_length, "Equihash solution")
    header = raw[:at]
    count, at = _read_compact(raw, at, "block transaction count")
    transactions = []
    for index in range(count):
        tx = _parse_at(raw, at)
        transactions.append(tx)
        at = tx.stop
    if at != len(raw):
        _fail("trailing block bytes")
    return header, transactions


def _source_frame(root: Path) -> tuple[bytes, bytes, list[Transaction]]:
    raw = bytes.fromhex((root / SOURCE_BLOCK).read_text(encoding="utf-8"))
    header, transactions = _parse_block(raw)
    if not transactions:
        _fail("pinned Sapling block has no transactions")
    return raw, header, transactions


def _wire_input(item: TransparentInput) -> bytes:
    return item.outpoint + compact(len(item.script_sig)) + item.script_sig + item.sequence


def _portable_parts(root: Path) -> Json:
    vectors = zebra_vectors(root)
    spend_source, transparent_source, joinsplit_source = (
        parse_transaction(vectors[index]["tx"]) for index in (0, 1, 5)
    )
    if (len(transparent_source.inputs), len(transparent_source.outputs), len(spend_source.spends),
            len(transparent_source.sapling_outputs), len(joinsplit_source.join_splits)) != (2, 2, 3, 3, 1):
        _fail("pinned ZIP 243 rows no longer supply the portable typed source slices")
    if joinsplit_source.join_split_pubkey is None or joinsplit_source.join_split_signature is None:
        _fail("pinned ZIP 243 JoinSplit source lacks transaction authorization")
    if spend_source.binding_signature is None:
        _fail("pinned ZIP 243 shielded source lacks a binding signature")
    return {
        "inputs": tuple(_wire_input(item) for item in transparent_source.inputs),
        "outputs": tuple(item.wire for item in transparent_source.outputs),
        "spends": spend_source.spends,
        "saplingOutputs": transparent_source.sapling_outputs,
        "joinSplits": joinsplit_source.join_splits,
        "joinAuthorization": joinsplit_source.join_split_pubkey + joinsplit_source.join_split_signature,
        "bindingSignature": spend_source.binding_signature,
        "sourceVectors": {"spends": 0, "transparentAndOutputs": 1, "joinSplits": 5},
    }


def _portable_transaction(root: Path, *, inputs: Iterable[bytes] | None = None,
                          outputs: Iterable[bytes] | None = None, balance: int = -37,
                          spends: Iterable[bytes] | None = None,
                          sapling_outputs: Iterable[bytes] | None = None,
                          joins: Iterable[bytes] | None = None) -> bytes:
    """Build a synthetic V4 body whose every curve-bearing slice is source-valid."""
    parts = _portable_parts(root)
    input_items = list(parts["inputs"] if inputs is None else inputs)
    output_items = list(parts["outputs"] if outputs is None else outputs)
    if outputs is None:
        output_items.append(_output(9_876_543, b"\x53\x87"))
    spend_items = list(parts["spends"][:2] if spends is None else spends)
    sapling_items = list(parts["saplingOutputs"][:2] if sapling_outputs is None else sapling_outputs)
    join_items = list(parts["joinSplits"] if joins is None else joins)
    return _transaction(input_items, output_items, lock=0xCAFEBABE, expiry=0xDEADBEEF, balance=balance,
                        spends=spend_items, sapling_outputs=sapling_items, joins=join_items,
                        join_authorization=parts["joinAuthorization"] if join_items else None,
                        binding_signature=parts["bindingSignature"] if spend_items or sapling_items else None)


def _wrapper(header: bytes, tx: bytes) -> bytes:
    return header + compact(1) + tx


def _policy(raw: bytes, context: Json) -> tuple[Json | None, Json | None]:
    tx = parse_transaction(raw)
    raw_type = context["rawHashType"]
    target = context["target"]
    balance = int.from_bytes(tx.balance, "little", signed=True)
    if abs(balance) > MAX_MONEY or (balance != 0 and not tx.spends and not tx.sapling_outputs):
        return {"kind": "source", "code": "transaction-parse"}, None
    if raw_type > 0xFF:
        return {"kind": "context", "code": "raw-hash-type-word"}, None
    if target["kind"] == "none" and raw_type != 1:
        return {"kind": "context", "code": "no-input-hash-type"}, None
    if target["kind"] == "transparent" and not 0 <= target["amount"] <= MAX_MONEY:
        return {"kind": "context", "code": "amount-range"}, None
    return None, None


def _case(identifier: str, family: str, raw: bytes, context: Json, *, provenance: Json,
          header: bytes | None = None, literal: str | None = None, block: bytes | None = None,
          transaction_index: int = 0, span: tuple[int, int] | None = None,
          zebra_policy: Json | None = None, zcashd_policy: Json | None = None) -> Json:
    expected = reference(raw, context)
    if literal is not None and expected["digest"] != literal:
        _fail(f"{identifier}: independent Python construction differs from literal ZIP 243 digest")
    if header is not None:
        if block is not None:
            _fail("case cannot supply both a header and a block")
        block = _wrapper(header, raw)
    default_zebra, default_zcashd = _policy(raw, context)
    result = {"id": identifier, "family": family, "tx": raw, "context": context, "expected": expected,
              "literalDigest": literal, "provenance": {**provenance, "executionDomain": FAMILY_METADATA[family]["domain"]},
              "block": block, "transactionIndex": transaction_index, "span": span}
    if zebra_policy if zebra_policy is not None else default_zebra:
        result["zebraPolicy"] = zebra_policy if zebra_policy is not None else default_zebra
    if zcashd_policy if zcashd_policy is not None else default_zcashd:
        result["zcashdPolicy"] = zcashd_policy if zcashd_policy is not None else default_zcashd
    return result


def _canonical_modes(root: Path, header: bytes) -> list[Json]:
    raw, parts = _portable_transaction(root), _portable_parts(root)
    labels = (("all", 1), ("none", 2), ("single", 3), ("all-anyonecanpay", 0x81),
              ("none-anyonecanpay", 0x82), ("single-anyonecanpay", 0x83))
    return [_case(f"v4-mode-{label}", "v4-canonical-modes", raw,
                  transparent(0x76B809BB, raw_type, 1, b"\x51\xab\x4f", 42), header=header,
                  provenance={"kind": "synthetic-v4-portable-source-slices", "mode": label,
                              "sourceVectors": parts["sourceVectors"],
                              "purpose": "distinct transparent and source-typed shielded components expose ZIP 243 selection"})
            for label, raw_type in labels]


def portable_cases(root: Path) -> list[Json]:
    """The nine pinned literal rows appended to the selected upstream corpus."""
    _, header, _ = _source_frame(root)
    return _portable_literal_cases(root, header)


def _raw_hash_cases(root: Path, header: bytes) -> list[Json]:
    raw = _portable_transaction(root)
    parts = _portable_parts(root)
    sweep = [_case(f"v4-raw-tag-{tag:03d}", "v4-raw-hash-types", raw,
                   transparent(0x76B809BB, tag, 1, b"\x51\xab\x4f", 42), header=header,
                   provenance={"kind": "synthetic-v4-raw-source-slices", "rawHashType": tag,
                               "sourceVectors": parts["sourceVectors"],
                               "purpose": "all 256 raw low-byte values retain mask selection and raw framing"})
             for tag in range(256)]
    for word in (0x00000101, 0x01000001, 0x7FFFFFFF, 0x80000001, 0xFFFFFFFF, 0x80000083):
        sweep.append(_case(f"v4-upper-word-{word:08x}", "v4-upper-word-tags", raw,
                           transparent(0x76B809BB, word, 1, b"\x51", 42), header=header,
                           provenance={"kind": "synthetic-v4-raw-source-slices", "rawHashType": word,
                                       "sourceVectors": parts["sourceVectors"],
                                       "purpose": "component mask and final full UInt32 framing differ"}))
    return sweep


def _single_cases(root: Path, header: bytes) -> list[Json]:
    parts = _portable_parts(root)
    missing = _portable_transaction(root, outputs=[parts["outputs"][0]], spends=[parts["spends"][0]],
                                    sapling_outputs=[parts["saplingOutputs"][0]], joins=[])
    return [
        _case("v4-single-same-index-output", "v4-single", _portable_transaction(root),
              transparent(0x76B809BB, 3, 1, b"", 0), header=header,
              provenance={"kind": "synthetic-v4-single-source-slices", "sourceVectors": parts["sourceVectors"],
                          "purpose": "nonzero selected input selects matching output"}),
        _case("v4-single-without-output", "v4-single", missing, transparent(0x76B809BB, 3, 1, b"", 0),
              header=header, provenance={"kind": "synthetic-v4-single-source-slices", "sourceVectors": parts["sourceVectors"],
                                          "purpose": "valid selected input has zero output component"}),
    ]


def _structure_cases(root: Path, header: bytes) -> list[Json]:
    parts = _portable_parts(root)
    no_actions = _portable_transaction(root, balance=0, spends=[], sapling_outputs=[], joins=[])
    spend_only = _portable_transaction(root, balance=-11, spends=[parts["spends"][0]], sapling_outputs=[], joins=[])
    output_only = _portable_transaction(root, balance=17, spends=[], sapling_outputs=[parts["saplingOutputs"][0]], joins=[])
    mixed = _portable_transaction(root, joins=[])
    rows = (("v4-structure-neither", no_actions, "no shielded collections"),
            ("v4-structure-spend-only", spend_only, "only Sapling spends"),
            ("v4-structure-output-only", output_only, "only Sapling outputs"),
            ("v4-structure-mixed-two-each", mixed, "two distinct spends and two distinct outputs"))
    return [_case(identifier, "v4-sapling-structure", raw, no_input(0x76B809BB, 1), header=header,
                  provenance={"kind": "synthetic-v4-structure-source-slices", "sourceVectors": parts["sourceVectors"],
                              "purpose": purpose})
            for identifier, raw, purpose in rows]


def _balance_cases(root: Path, header: bytes) -> list[Json]:
    rows = (("v4-balance-zero", 0), ("v4-balance-positive", 73), ("v4-balance-negative", -73),
            ("v4-balance-i64-min", MIN_I64), ("v4-balance-i64-max", MAX_I64))
    result = [_case(identifier, "v4-signed-balance", _portable_transaction(root, balance=balance),
                    no_input(0x76B809BB, 1), header=header,
                    provenance={"kind": "synthetic-v4-signed-balance-source-slices", "balance": balance,
                                "sourceVectors": _portable_parts(root)["sourceVectors"],
                                "purpose": "raw signed valueBalance bytes are preserved"})
              for identifier, balance in rows]
    absent = _transaction([], [], lock=0xFFFFFFFF, expiry=0, balance=73)
    result.append(_case("v4-empty-nonzero-sapling-balance", "v4-absent-sapling-balance", absent,
                        no_input(0x76B809BB, 1), header=header,
                        provenance={"kind": "synthetic-v4-empty-nonzero-balance", "balance": 73,
                                    "purpose": "raw digest preserves bytes; contextual SourceSaplingBalance rejects"}))
    return result


def _set_byte(raw: bytes, offset: int) -> bytes:
    changed = bytearray(raw)
    changed[offset] ^= 1
    return bytes(changed)


def _field_cases(root: Path, header: bytes) -> list[Json]:
    raw = _portable_transaction(root)
    tx = parse_transaction(raw)
    spend_start, output_start = tx.spend_starts[0], tx.sapling_output_starts[0]
    rows: list[tuple[str, str, bytes, str]] = []
    # Replace the value commitment with another pinned reader-compatible
    # encoding. Separately exercise a changed byte that is not a typed point.
    rows.append(("v4-spend-cv-included", "v4-included-fields",
                 raw[:spend_start] + tx.spends[1][:32] + raw[spend_start + 32:], "Sapling spend cv is included"))
    rows.append(("v4-spend-cv-invalid-encoding", "v4-included-fields", _set_byte(raw, spend_start),
                 "raw commitment bytes are hashed even when a typed point reader refuses them"))
    for name, offset in (("anchor", 32), ("nullifier", 64), ("rk", 96), ("proof", 128)):
        rows.append((f"v4-spend-{name}-included", "v4-included-fields", _set_byte(raw, spend_start + offset),
                     f"Sapling spend {name} is included"))
    for name, offset in (("cv", 0), ("cmu", 32), ("ephemeral-key", 64), ("encrypted-ciphertext", 96),
                         ("out-ciphertext", 676), ("proof", 756)):
        rows.append((f"v4-output-{name}-included", "v4-included-fields", _set_byte(raw, output_start + offset),
                     f"Sapling output {name} is included"))
    rows.extend((
        ("v4-spend-auth-signature-excluded", "v4-excluded-signatures", _set_byte(raw, spend_start + 320),
         "spendAuthSig is excluded"),
        ("v4-binding-signature-excluded", "v4-excluded-signatures", _set_byte(raw, tx.binding_signature_start or 0),
         "bindingSig is excluded"),
        ("v4-joinsplit-signature-excluded", "v4-excluded-signatures",
         _set_byte(raw, (tx.join_split_authorization_start or 0) + 32), "joinSplitSig is excluded"),
        ("v4-transparent-script-signature-excluded", "v4-excluded-signatures", _set_byte(raw, tx.inputs[0].script_start),
         "transparent scriptSig is excluded"),
    ))
    cases = [_case(identifier, family, candidate, no_input(0x76B809BB, 1), header=header,
                   provenance={"kind": "synthetic-v4-field-mutation-source-slices",
                               "sourceVectors": _portable_parts(root)["sourceVectors"], "purpose": purpose},
                   zebra_policy={"kind": "source", "code": "transaction-parse"}
                   if identifier == "v4-spend-cv-invalid-encoding" else None)
             for identifier, family, candidate, purpose in rows]
    baseline = reference(raw, no_input(0x76B809BB, 1))["digest"]
    for item in cases:
        if item["family"] == "v4-included-fields" and item["expected"]["digest"] == baseline:
            _fail(f"{item['id']}: included-field mutation collided with baseline digest")
        if item["family"] == "v4-excluded-signatures" and item["expected"]["digest"] != baseline:
            _fail(f"{item['id']}: excluded signature changed digest")
    return cases



def _joinsplit_cases(root: Path, header: bytes) -> list[Json]:
    parts = _portable_parts(root)
    extra_source = parse_transaction(zebra_vectors(root)[2]["tx"])
    if len(extra_source.join_splits) < 2:
        _fail("pinned ZIP 243 rows no longer supply a second V4 JoinSplit")
    base = _portable_transaction(root)
    tx = parse_transaction(base)
    one = _portable_transaction(root, joins=[parts["joinSplits"][0]])
    two = _portable_transaction(root, joins=[parts["joinSplits"][0], extra_source.join_splits[1]])
    one_tx = parse_transaction(one)
    rows = [
        ("v4-joinsplit-zero", _portable_transaction(root, joins=[]), "zero V4 JoinSplits"),
        ("v4-joinsplit-one", one, "one complete V4 JoinSplit and one public key"),
        ("v4-joinsplit-two-distinct", two, "multiple distinct V4 JoinSplits and one public key"),
        ("v4-joinsplit-proof-included", _set_byte(base, tx.join_split_starts[0] + 304), "Groth16 proof included"),
        ("v4-joinsplit-public-key-included", _set_byte(base, tx.join_split_authorization_start or 0),
         "transaction JoinSplit public key included once"),
        ("v4-joinsplit-authorization-signature-excluded", _set_byte(base, (tx.join_split_authorization_start or 0) + 32),
         "JoinSplit authorization signature excluded"),
    ]
    cases = [_case(identifier, "v4-joinsplits", raw, no_input(0x76B809BB, 1), header=header,
                   provenance={"kind": "synthetic-v4-joinsplit-source-slices", "sourceVectors": parts["sourceVectors"],
                               "purpose": purpose})
             for identifier, raw, purpose in rows]
    if cases[0]["expected"]["digest"] == cases[1]["expected"]["digest"]:
        _fail("zero and one V4 JoinSplit unexpectedly collide")
    if cases[1]["expected"]["digest"] != cases[-1]["expected"]["digest"]:
        _fail("V4 JoinSplit signature unexpectedly affects ZIP 243 reference")
    if one_tx.join_split_pubkey is None:
        _fail("one-JoinSplit fixture lacks public key")
    return cases


def _script_cases(root: Path, header: bytes) -> list[Json]:
    raw = _portable_transaction(root)
    script252 = b"\xab\x51" + bytes(range(250))
    rows = (("v4-script-empty", b""), ("v4-script-ordinary-content", b"\x6a\x4c\x03\x00\xff\x80"),
            ("v4-script-252", script252), ("v4-script-253", script252 + b"\xac"))
    return [_case(identifier, "v4-scripts", raw, transparent(0x76B809BB, 1, 0, script, 42), header=header,
                  provenance={"kind": "synthetic-v4-script-source-slices",
                              "sourceVectors": _portable_parts(root)["sourceVectors"], "length": len(script),
                              "purpose": "scriptCode retains canonical CompactSize framing"})
            for identifier, script in rows]


def _transaction_wide_cases(root: Path, header: bytes) -> list[Json]:
    parts = _portable_parts(root)
    with_inputs = _portable_transaction(root)
    no_inputs = _portable_transaction(root, inputs=[], balance=1)
    rows = (("v4-transaction-wide-with-transparent-inputs", with_inputs),
            ("v4-transaction-wide-without-transparent-inputs", no_inputs))
    ordinary = [_case(identifier, "v4-transaction-wide", raw, no_input(0x76B809BB, 1), header=header,
                      provenance={"kind": "synthetic-v4-transaction-wide-source-slices",
                                  "sourceVectors": parts["sourceVectors"],
                                  "purpose": "no-input digest is independent of transparent script and amount context"})
                for identifier, raw in rows]
    directed = (
        ("with-transparent-inputs", with_inputs, (0x02, 0x03, 0x41, 0x81, 0x82, 0x83, 0x101)),
        ("without-transparent-inputs", no_inputs, (0x02, 0x41)),
    )
    return [*ordinary, *(
        _case(f"v4-raw-no-input-{body}-{word:02x}", RAW_NO_INPUT_FAMILY, raw,
              no_input(0x76B809BB, word), header=header,
              provenance={"kind": "synthetic-v4-raw-no-input-source-slices", "sourceVectors": parts["sourceVectors"],
                          "purpose": "keep the requested hash type without selecting a transparent input"})
        for body, raw, words in directed for word in words
    )]


def _context_cases(root: Path, header: bytes) -> list[Json]:
    raw = _portable_transaction(root)
    rows = (
        ("v4-context-symbolic-input-0", transparent(0x76B809BB, 1, 0, b"\x51", 41),
         "first ordered input and its supplied script/amount"),
        ("v4-context-symbolic-input-1", transparent(0x76B809BB, 1, 1, b"\x52", 42),
         "second ordered input and its supplied script/amount"),
        ("v4-context-symbolic-wrong-amount", transparent(0x76B809BB, 1, 1, b"\x52", 43),
         "same input with a deliberately wrong supplied amount"),
        ("v4-context-symbolic-wrong-script", transparent(0x76B809BB, 1, 1, b"\x53", 42),
         "same input with a deliberately wrong supplied script"),
    )
    cases = [_case(identifier, "v4-source-context", raw, context, header=header,
                   provenance={"kind": "symbolic-v4-context-control",
                               "sourceVectors": _portable_parts(root)["sourceVectors"],
                               "contextDisposition": "Raw digest context only; external resolved-output and script-fidelity premises remain explicit.",
                               "purpose": purpose})
             for identifier, context, purpose in rows]
    if len({item["expected"]["digest"] for item in cases}) != len(cases):
        _fail("symbolic V4 context controls unexpectedly collide")
    return cases


def _branch_registry(root: Path) -> list[Json]:
    rows = {row["constructor"]: row for row in upgrade_identities.load(root)}
    text = (root / BRANCH_REGISTRY).read_text(encoding="utf-8")
    branches = {name: int(value, 16) for name, value in re.findall(r"\| \.([A-Za-z0-9_]+) => some (0x[0-9a-fA-F]+)", text)}
    names = ("sapling", "blossom", "heartwood", "canopy", "nu5", "nu6", "nu6_1", "nu6_2", "nu6_3")
    if set(names) - rows.keys() or set(names) - branches.keys():
        _fail("generated upgrade identities and branch registry lack a V4 epoch")
    return [{"constructor": name, "label": rows[name]["label"], "branchId": branches[name],
             "registryCode": rows[name]["code"]} for name in names]


def _epoch_cases(root: Path, header: bytes) -> list[Json]:
    raw = _portable_transaction(root)
    return [_case(f"v4-epoch-{row['constructor'].replace('_', '-')}", "v4-epochs", raw,
                  no_input(row["branchId"], 1), header=header,
                  provenance={"kind": "registry-derived-v4-epoch", "era": row["constructor"],
                              "label": row["label"], "registryCode": row["registryCode"],
                              "registry": BRANCH_REGISTRY.as_posix(),
                              "sourceVectors": _portable_parts(root)["sourceVectors"]})
            for row in _branch_registry(root)]


def _source_cases(root: Path) -> list[Json]:
    block, _, transactions = _source_frame(root)
    shielded = [(index, tx) for index, tx in enumerate(transactions) if tx.spends and tx.sapling_outputs]
    resolved = [(index, tx) for index, tx in enumerate(transactions) if len(tx.inputs) >= 2]
    if not shielded or not resolved:
        _fail("pinned original Sapling block lacks shielded and multi-input source occurrences")
    shielded_index, shielded_tx = shielded[-1]
    resolved_index, resolved_tx = resolved[0]
    branch = next(row["branchId"] for row in _branch_registry(root) if row["constructor"] == "sapling")
    common = {"kind": "original-zebra-sapling-v4", "path": SOURCE_BLOCK.as_posix(), "revision": inventory.ZEBRA_PIN}
    cases = [_case(f"v4-original-sapling-block-tx{shielded_index:02d}", "v4-source-context", shielded_tx.raw,
                   no_input(branch, 1), block=block, transaction_index=shielded_index,
                   span=(shielded_tx.start, shielded_tx.stop),
                   provenance={**common, "transactionIndex": shielded_index,
                               "span": (shielded_tx.start, shielded_tx.stop), "purpose":
                               "exact original Sapling transaction occurrence; no historical previous-output claim"})]
    for input_index, amount, script in ((0, 101, b"\x51"), (1, 202, b"\x52")):
        cases.append(_case(f"v4-original-sapling-block-tx{resolved_index:02d}-input{input_index}",
                           "v4-source-context", resolved_tx.raw,
                           transparent(branch, 1, input_index, script, amount), block=block,
                           transaction_index=resolved_index, span=(resolved_tx.start, resolved_tx.stop),
                           provenance={**common, "transactionIndex": resolved_index,
                                       "span": (resolved_tx.start, resolved_tx.stop),
                                       "contextDisposition": "Distinct supplied raw contexts bind ordered source inputs only; resolved outputs and script fidelity remain external premises.",
                                       "purpose": f"original ordered transparent input {input_index} with distinct amount"}))
    if cases[-1]["expected"]["digest"] == cases[-2]["expected"]["digest"]:
        _fail("distinct original source input contexts unexpectedly collide")
    return cases


def native_negative_cases(root: Path) -> list[Json]:
    """Known published-source disagreement, kept out of the policy registry."""
    _, header, _ = _source_frame(root)
    raw = _portable_transaction(root)
    return [_case("v4-nu5-pdf-literal-zebra-refusal", "v4-published-source-discrepancy", raw,
                  no_input(0xF919A198, 1), header=header,
                  provenance={"kind": "published-source-discrepancy", "literal": "0xf919a198",
                              "selectedRegistryLiteral": "0xc2d6d0b4", "source": "NU5 protocol PDF planning literal",
                              "purpose": "Zebra must refuse disputed non-registry branch; it is not policy evidence"},
                  zebra_policy={"kind": "context", "code": "branch-id"})]


def _spent_amount_cases(root: Path, header: bytes) -> list[Json]:
    raw = _portable_transaction(root)
    return [_case(f"v4-spent-amount-{label}", "v4-signed-spent-amounts", raw,
                  transparent(0x76B809BB, 1, 1, b"\x51", amount), header=header,
                  provenance={"kind": "synthetic-explicit-context", "amount": amount,
                              "purpose": "the raw context uses exact signed i64, not MoneyRange"})
            for label, amount in (("zero", 0), ("negative", -7), ("max-money", MAX_MONEY),
                                  ("i64-min", MIN_I64), ("i64-max", MAX_I64))]


def qualification_cases(root: Path) -> list[Json]:
    """All positive independent-digest cases, including ordinary and broad raw lanes."""
    _, header, _ = _source_frame(root)
    literals = [_case(vector["id"], vector["family"], vector["tx"], vector["context"], header=header,
                      literal=vector["literalDigest"], provenance=vector["provenance"])
                for vector in zebra_vectors(root)]
    return [*literals, *_canonical_modes(root, header), *portable_cases(root), *_raw_hash_cases(root, header),
            *_single_cases(root, header), *_structure_cases(root, header), *_balance_cases(root, header),
            *_field_cases(root, header), *_joinsplit_cases(root, header), *_script_cases(root, header),
            *_spent_amount_cases(root, header),
            *_transaction_wide_cases(root, header), *_context_cases(root, header), *_source_cases(root),
            *_epoch_cases(root, header), *native_negative_cases(root)]


def typed_refusals() -> list[Json]:
    """Raw-helper refusals that happen before a digest request is issued."""
    raw = _asymmetric_transaction()
    return [
        {"id": "v4-bad-transparent-index", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": transparent(0x76B809BB, 1, 9, b"", 0), "kind": "context", "code": "inputIndex"},
        {"id": "v4-single-bad-input-index", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": transparent(0x76B809BB, 3, 9, b"", 0), "kind": "context", "code": "inputIndex"},
        {"id": "v4-single-acp-bad-input-index", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": transparent(0x76B809BB, 0x83, 9, b"", 0), "kind": "context", "code": "inputIndex"},
        {"id": "v4-amount-above-i64", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": {"branchId": 0x76B809BB, "rawHashType": 1,
                     "target": {"kind": "transparent", "index": 0, "scriptCode": "", "amount": MAX_I64 + 1}},
         "kind": "context", "code": "amountRange"},
        {"id": "v4-amount-below-i64", "family": "signature-digest-typed-refusals", "raw": raw,
         "context": {"branchId": 0x76B809BB, "rawHashType": 1,
                     "target": {"kind": "transparent", "index": 0, "scriptCode": "", "amount": MIN_I64 - 1}},
         "kind": "context", "code": "amountRange"},
        {"id": "v4-wrong-version", "family": "signature-digest-typed-refusals",
         "raw": (V4_WORD ^ 1).to_bytes(4, "little") + raw[4:], "context": no_input(0x76B809BB, 1),
         "kind": "wire", "code": "unsupported"},
        {"id": "v4-wrong-group", "family": "signature-digest-typed-refusals",
         "raw": raw[:4] + (V4_GROUP ^ 1).to_bytes(4, "little") + raw[8:], "context": no_input(0x76B809BB, 1),
         "kind": "wire", "code": "unsupported"},
        {"id": "v4-trailing-byte", "family": "signature-digest-typed-refusals", "raw": raw + b"\x00",
         "context": no_input(0x76B809BB, 1), "kind": "wire", "code": "malformed"},
    ]


def _set_final(expected: Json, message: bytes) -> Json:
    final = expected["final"]
    expected["digest"] = final["digest"] = _hash(bytes.fromhex(final["personalization"]), message).hex()
    final["input"] = message.hex()
    return expected


def _replace_component(expected: Json, stage: str, message: bytes) -> Json:
    item = next((entry for entry in expected["components"] if entry["stage"] == stage), None)
    if item is None:
        _fail(f"wrong construction requires active {stage} component")
    digest = _hash(PERSONALIZATIONS[stage], message)
    item.update(input=message.hex(), digest=digest.hex())
    final = bytearray.fromhex(expected["final"]["input"])
    offset = 8 + 32 * COMPONENT_ORDER.index(stage)
    final[offset:offset + 32] = digest
    return _set_final(expected, bytes(final))


def _mutant(raw: bytes, context: Json, kind: str) -> Json:
    tx, expected = parse_transaction(raw), reference(raw, context)
    if kind == "include-spend-auth-signature":
        return _replace_component(expected, "saplingSpends", b"".join(tx.spends))
    if kind == "omit-spend-proof":
        return _replace_component(expected, "saplingSpends", b"".join(item[:128] for item in tx.spends))
    if kind == "suppress-shielded-none":
        final = bytearray.fromhex(expected["final"]["input"])
        shielded = ("joinSplits", "saplingSpends", "saplingOutputs")
        for stage in shielded:
            offset = 8 + 32 * COMPONENT_ORDER.index(stage)
            final[offset:offset + 32] = ZERO32
        expected["components"] = [entry for entry in expected["components"] if entry["stage"] not in shielded]
        return _set_final(expected, bytes(final))
    if kind == "normalize-negative-balance":
        final = bytearray.fromhex(expected["final"]["input"])
        final[208:216] = b"\x00" * 8
        return _set_final(expected, bytes(final))
    if kind == "v3-joinsplit-width":
        message = b"".join(item + b"\x00" * 104 for item in tx.join_splits) + (tx.join_split_pubkey or b"")
        return _replace_component(expected, "joinSplits", message)
    if kind == "omit-joinsplit-public-key":
        return _replace_component(expected, "joinSplits", b"".join(tx.join_splits))
    raise AssertionError(kind)


def wrong_digest_constructions(cases: list[Json]) -> list[Json]:
    """Deliberately wrong, internally associated request/reply transcripts."""
    by_id = {item["id"]: item for item in cases}
    selected = (
        ("v4-include-spend-auth-signature", "v4-mode-all", "include-spend-auth-signature"),
        ("v4-omit-spend-proof", "v4-mode-all", "omit-spend-proof"),
        ("v4-suppress-shielded-under-none", "v4-mode-none", "suppress-shielded-none"),
        ("v4-normalize-negative-balance", "v4-mode-all", "normalize-negative-balance"),
        ("v4-reuse-v3-joinsplit-width", "v4-mode-all", "v3-joinsplit-width"),
        ("v4-omit-joinsplit-public-key", "v4-mode-all", "omit-joinsplit-public-key"),
    )
    controls = []
    for identifier, case_id, kind in selected:
        case = by_id[case_id]
        changed = _mutant(case["tx"], case["context"], kind)
        if changed["digest"] == case["expected"]["digest"]:
            _fail(f"{identifier}: intentional independent construction collided")
        controls.append({"id": identifier, "case": case_id, "candidate": changed,
                         "expectedDigest": case["expected"]["digest"]})
    return controls


def primitive_cases() -> list[Json]:
    """Direct BLAKE2b-256 request fixtures for all ZIP 243 personalizations."""
    messages = {"empty": b"", "127": bytes(range(127)), "128": bytes(range(128)),
                "129": bytes(index & 0xFF for index in range(129))}
    persons = {**PERSONALIZATIONS, "final": FINAL_PREFIX + (0x10203040).to_bytes(4, "little")}
    return [{"id": f"primitive-v4-{stage}-{label}", "family": "blake2b256-primitives",
             "personalization": person.hex(), "input": message.hex(), "digest": _hash(person, message).hex(),
             "provenance": "Independent hashlib BLAKE2b-256 request"}
            for stage, person in persons.items() for label, message in messages.items()]


def static_check(root: Path) -> None:
    vectors = zebra_vectors(root)
    if len(vectors) != 10:
        _fail("literal vector count changed")
    if len(portable_cases(root)) != 9:
        _fail("portable ZIP 243 literal inventory differs")
    cases = qualification_cases(root)
    by_id = {item["id"]: item for item in cases}
    if len(by_id) != len(cases):
        _fail("qualification case IDs are duplicated")
    sweep = [item for item in cases if item["family"] == "v4-raw-hash-types"]
    if {item["context"]["rawHashType"] for item in sweep} != set(range(256)):
        _fail("raw hash-type byte sweep is incomplete")
    no_input_coverage = {
        (bool(parse_transaction(item["tx"]).inputs), item["context"]["rawHashType"])
        for item in cases if item["family"] == RAW_NO_INPUT_FAMILY and item["context"]["target"] == {"kind": "none"}
    }
    if no_input_coverage != {
        (True, 0x02), (True, 0x03), (True, 0x41), (True, 0x81), (True, 0x82), (True, 0x83), (True, 0x101),
        (False, 0x02), (False, 0x41),
    }:
        _fail("directed no-input hash types or transparent source coverage differs")
    if not all(reference(item["tx"], item["context"])["digest"] == item["expected"]["digest"] for item in cases):
        _fail("stored ZIP 243 reference result is not reproducible")
    if any(item["literalDigest"] != item["expected"]["digest"] for item in cases if item["literalDigest"] is not None):
        _fail("literal ZIP 243 digest differs from independent construction")
    if len([item for item in cases if item["family"] == "v4-epochs"]) != 9:
        _fail("registry-derived V4 epoch inventory differs")
    enabled = by_id["v4-structure-neither"]["expected"]
    if [item["stage"] for item in enabled["components"]] != ["prevouts", "sequence", "outputs"]:
        _fail("empty V4 enabled components differ")
    if len(bytes.fromhex(by_id["v4-transaction-wide-without-transparent-inputs"]["expected"]["final"]["input"])) != 220:
        _fail("no-input V4 final message does not have 220 bytes")
    for identifier, length in (("v4-script-empty", 269), ("v4-script-252", 521), ("v4-script-253", 524)):
        if len(bytes.fromhex(by_id[identifier]["expected"]["final"]["input"])) != length:
            _fail(f"{identifier}: V4 final message length differs from CompactSize construction")
    upper = by_id["v4-upper-word-80000001"]["expected"]
    if bytes.fromhex(upper["final"]["input"])[216:220] != (0x80000001).to_bytes(4, "little"):
        _fail("full raw V4 hash-type word is not retained in final framing")
    source = by_id[next(identifier for identifier in by_id if identifier.startswith("v4-original-sapling-block-"))]
    if source["span"] is None or source["block"][source["span"][0]:source["span"][1]] != source["tx"]:
        _fail("original Sapling source occurrence does not bind exact transaction bytes")
    if len(primitive_cases()) != 28:
        _fail("V4 primitive request inventory differs")


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[Json]:
    """Retain all shared original-block/pin identities and add ZIP 243 sources."""
    return [*inventory.input_identities(root, assets, archives), identity(root / VECTOR),
            identity(root / PORTABLE_VECTOR), identity(root / BRANCH_REGISTRY)]
