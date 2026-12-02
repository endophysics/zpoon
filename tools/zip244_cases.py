"""Pinned ZIP-244 literals and adversarial inputs for the independent reference.

The only upstream expectations read here are the frozen literal values in Zebra's
pinned ``zip0244.rs`` source.  Raw structural fixtures may be borrowed from
``v5_cases``; neither Lean nor a native digest observer contributes an expected
message or digest.
"""
from __future__ import annotations

from copy import deepcopy
from functools import lru_cache
import hashlib
from pathlib import Path
import re
from typing import Any

import zip244_reference as reference
import zip244_signed_values as signed_values
Json = dict[str, Any]
ZEBRA_VECTOR = Path("vendor/zebra/zebra-test/src/zip0244.rs")
ZEBRA_VECTOR_SHA256 = "9fde61fb10ecdf57f592a27163d9a6b073774a7dca223634be4b804e1592a3f4"
ZEBRA_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"

_SLOT_TYPES = (
    ("sighash-all", "sighash_all", 0x01),
    ("sighash-none", "sighash_none", 0x02),
    ("sighash-single", "sighash_single", 0x03),
    ("sighash-all-anyonecanpay", "sighash_all_anyone", 0x81),
    ("sighash-none-anyonecanpay", "sighash_none_anyone", 0x82),
    ("sighash-single-anyonecanpay", "sighash_single_anyone", 0x83),
)


def _fail(detail: str) -> None:
    raise ValueError(f"ZIP 244 fixture: {detail}")


def _balanced(text: str, at: int) -> tuple[str, int]:
    """Return one Rust braced expression at ``at`` and its exclusive endpoint."""
    pairs = {"[": "]", "(": ")", "{": "}"}
    if at >= len(text) or text[at] not in pairs:
        _fail("expected a balanced Rust expression")
    stack, end = [pairs[text[at]]], at + 1
    while stack:
        if end >= len(text):
            _fail("unterminated Rust expression")
        character = text[end]
        if character in pairs:
            stack.append(pairs[character])
        elif character == stack[-1]:
            stack.pop()
        end += 1
    return text[at:end], end


def _rust_blocks(text: str) -> list[str]:
    result = []
    for match in re.finditer(r"(?m)^\s{8}TestVector\s*\{", text):
        block, _ = _balanced(text, text.index("{", match.start()))
        result.append(block)
    if len(result) != 10:
        _fail(f"pinned Zebra source supplied {len(result)} TestVector literals, not ten")
    return result


def _field(block: str, name: str) -> str:
    match = re.search(rf"\b{re.escape(name)}\s*:\s*", block)
    if match is None:
        _fail(f"Zebra vector omits {name}")
    at, stack = match.end(), []
    pairs = {"[": "]", "(": ")", "{": "}"}
    while at < len(block):
        character = block[at]
        if character in pairs:
            stack.append(pairs[character])
        elif stack and character == stack[-1]:
            stack.pop()
        elif character == "," and not stack:
            return block[match.end():at].strip()
        at += 1
    _fail(f"Zebra vector {name} has no terminating comma")


def _bytes(expression: str, label: str) -> bytes:
    tokens = re.findall(r"0x[0-9a-fA-F]{2}", expression)
    residue = re.sub(r"0x[0-9a-fA-F]{2}|vec!|Some|None|[\[\]\(\),\s]", "", expression)
    if residue:
        _fail(f"Zebra vector {label} is not a byte literal")
    return bytes(int(item, 16) for item in tokens)


def _optional_bytes(block: str, name: str) -> bytes | None:
    expression = _field(block, name)
    if expression == "None":
        return None
    if not expression.startswith("Some(") or not expression.endswith(")"):
        _fail(f"Zebra vector {name} is not Option<[u8; 32]>")
    value = _bytes(expression[5:-1], name)
    if len(value) != 32:
        _fail(f"Zebra vector {name} does not contain 32 bytes")
    return value


def _integer(expression: str, label: str) -> int:
    if not re.fullmatch(r"-?(?:0x[0-9a-fA-F]+|\d+)", expression):
        _fail(f"Zebra vector {label} is not an integer literal")
    return int(expression, 0)


def _optional_index(block: str) -> int | None:
    expression = _field(block, "transparent_input")
    if expression == "None":
        return None
    match = re.fullmatch(r"Some\((\d+)\)", expression)
    if match is None:
        _fail("Zebra vector transparent_input has an unsupported form")
    return int(match.group(1))


def _script_pubkeys(block: str) -> list[bytes]:
    expression = _field(block, "script_pubkeys")
    if not expression.startswith("vec![") or not expression.endswith("]"):
        _fail("Zebra vector script_pubkeys is not a vec")
    inner = expression[5:-1]
    result = []
    at = 0
    while at < len(inner):
        while at < len(inner) and inner[at] in " \t\n,":
            at += 1
        if at == len(inner):
            break
        if not inner.startswith("vec![", at):
            _fail("Zebra vector script_pubkeys has a non-byte item")
        value, end = _balanced(inner, at + 4)
        result.append(_bytes(value, "script_pubkeys"))
        at = end
    return result


def _vector_record(block: str, number: int) -> Json:
    tx = _bytes(_field(block, "tx"), "tx")
    txid, auth, shielded = (_bytes(_field(block, name), name)
                           for name in ("txid", "auth_digest", "sighash_shielded"))
    if any(len(item) != 32 for item in (txid, auth, shielded)):
        _fail(f"Zebra vector {number} has a digest with wrong width")
    amounts_expression = _field(block, "amounts")
    if not amounts_expression.startswith("vec![") or not amounts_expression.endswith("]"):
        _fail(f"Zebra vector {number} amounts is not a vector")
    body = amounts_expression[5:-1].strip()
    amounts = [] if not body else [_integer(item.strip(), "amount") for item in body.split(",") if item.strip()]
    scripts = _script_pubkeys(block)
    if len(amounts) != len(scripts):
        _fail(f"Zebra vector {number} previous-output rows differ")
    slots = {}
    for label, field, _ in _SLOT_TYPES:
        value = _optional_bytes(block, field)
        slots[label] = None if value is None else value.hex()
    return {"number": number, "tx": tx, "txid": txid, "auth": auth, "shielded": shielded,
            "previousOutputs": [{"value": value, "scriptPubKey": script.hex()}
                                for value, script in zip(amounts, scripts, strict=True)],
            "transparentInput": _optional_index(block), "slots": slots}


@lru_cache(maxsize=None)
def zebra_vectors(root: Path) -> tuple[Json, ...]:
    """Load the ten frozen Zebra literal records while checking the exact pin."""
    raw = (root / ZEBRA_VECTOR).read_bytes()
    if hashlib.sha256(raw).hexdigest() != ZEBRA_VECTOR_SHA256:
        _fail("pinned zebra-test src/zip0244.rs SHA-256 differs")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise ValueError("ZIP 244 fixture: pinned Zebra source is not UTF-8") from error
    return tuple(_vector_record(block, number) for number, block in enumerate(_rust_blocks(text)))


def _base_request(identifier: str, tx: bytes, operation: str, signing: Json | None, *, job: int,
                  occurrence: int = 0, request: int | None = None, source: bytes | None = None,
                  start: int = 0, limit: int | None = None) -> Json:
    source = tx if source is None else source
    limit = len(source) if limit is None else limit
    return {"id": identifier, "job": job, "occurrence": occurrence, "request": request,
            "sourceHex": source.hex(), "start": start, "limit": limit,
            "operation": operation, "signing": signing}


def _domain(operation: str, branch: bytes) -> Json:
    if operation == "txid":
        stage, prefix = "v5TxId", reference.TXID_PREFIX
    elif operation == "authorization":
        stage, prefix = "v5Auth", reference.AUTH_PREFIX
    else:
        stage, prefix = "v5Signature", reference.TXID_PREFIX
    return {"rootStage": stage, "personalization": (prefix + branch).hex()}


def _fixture(identifier: str, family: str, request: Json, *, literal: Json | None = None,
             expected_refusal: Json | None = None, metadata: Json | None = None,
             native: Json | None = None) -> Json:
    automatic_native = native is None
    if automatic_native:
        native = ({"expectation": "success", "kind": "zebra-production"} if literal is not None
                  else {"expectation": "inapplicable"})
    if expected_refusal is not None and automatic_native:
        native = {"expectation": "refused", "kind": "observer-precondition",
                  "code": expected_refusal["code"]}
    result: Json = {"id": identifier, "family": family, "request": request, "native": native,
                    "pin": {"repository": "zebra", "revision": ZEBRA_PIN,
                            "path": ZEBRA_VECTOR.as_posix(), "sha256": ZEBRA_VECTOR_SHA256}}
    if metadata:
        result["metadata"] = metadata
    if expected_refusal is not None:
        result["expectedRefusal"] = expected_refusal
        return result
    evaluated = reference.evaluate(request)
    result["expected"] = {"classification": evaluated["classification"],
                          "domain": _domain(request["operation"], bytes.fromhex(evaluated["tree"]["personalization"])[-4:]),
                          "digest": evaluated["digest"]}
    if literal is not None:
        if literal["digest"] != evaluated["digest"]:
            _fail(f"{identifier}: independent hashlib construction differs from frozen literal")
        result["literal"] = literal
    return result


def literal_cases(root: Path) -> list[Json]:
    """All 60 positive frozen results, retaining their exact source slot metadata."""
    rows = []
    for vector in zebra_vectors(root):
        number, tx, previous = vector["number"], vector["tx"], vector["previousOutputs"]
        for suffix, operation, digest in (("txid", "txid", vector["txid"].hex()),
                                          ("authorization", "authorization", vector["auth"].hex())):
            identifier = f"zip244-literal-{number:02d}-{suffix}"
            request = _base_request(identifier, tx, operation, None, job=len(rows))
            rows.append(_fixture(identifier, "zip244-frozen-literal", request,
                                 literal={"slot": suffix, "digest": digest, "vector": number}))
        identifier = f"zip244-literal-{number:02d}-shielded"
        signing = {"target": "shielded", "inputIndex": None, "hashType": None,
                   "previousOutputs": previous}
        request = _base_request(identifier, tx, "signature", signing, job=len(rows), request=number)
        rows.append(_fixture(identifier, "zip244-frozen-literal", request,
                             literal={"slot": "sighash-shielded", "digest": vector["shielded"].hex(),
                                      "vector": number}))
        if vector["transparentInput"] is None:
            continue
        for label, _, hash_type in _SLOT_TYPES:
            digest = vector["slots"][label]
            if digest is None:
                continue
            identifier = f"zip244-literal-{number:02d}-{label}"
            signing = {"target": "transparent", "inputIndex": vector["transparentInput"],
                       "hashType": hash_type, "previousOutputs": previous}
            request = _base_request(identifier, tx, "signature", signing, job=len(rows), request=number)
            rows.append(_fixture(identifier, "zip244-frozen-literal", request,
                                 literal={"slot": label, "digest": digest, "vector": number}))
    if len(rows) != 60:
        _fail(f"frozen ZIP 244 source yielded {len(rows)} positive values, not 60")
    return rows


def invalid_single_cases(root: Path) -> list[Json]:
    """The six explicit checked-context failures omitted by the literal table."""
    rows = []
    for vector in zebra_vectors(root):
        if vector["number"] not in (0, 7, 8):
            continue
        if vector["transparentInput"] is None:
            _fail("pinned missing-SINGLE vector has no transparent target")
        for label, hash_type in (("single", 0x03), ("single-anyonecanpay", 0x83)):
            identifier = f"zip244-literal-{vector['number']:02d}-invalid-{label}"
            signing = {"target": "transparent", "inputIndex": vector["transparentInput"],
                       "hashType": hash_type, "previousOutputs": vector["previousOutputs"]}
            request = _base_request(identifier, vector["tx"], "signature", signing,
                                    job=len(rows), request=vector["number"])
            rows.append(_fixture(identifier, "zip244-invalid-single", request,
                                 expected_refusal={"kind": "context", "code": "single-missing-output"},
                                 metadata={"literalSlot": f"sighash-{label}", "vector": vector["number"]}))
    if len(rows) != 6:
        _fail("pinned ZIP 244 vectors did not yield six missing-SINGLE refusals")
    return rows


@lru_cache(maxsize=None)
def _v5_fixture_cases(root: Path) -> list[Json]:
    # This is intentionally the sole use of v5_cases: authored raw source fixtures,
    # not expected messages, digests, or native output.
    import v5_cases
    return v5_cases.cases(root)


def _fixture_source(case: Json) -> tuple[bytes, int, int]:
    supplied = case["input"]
    return bytes.fromhex(supplied["sourceHex"]), supplied["start"], supplied["limit"]


def _asymmetric_source(root: Path) -> tuple[bytes, int, int]:
    case = next(item for item in _v5_fixture_cases(root) if item["id"] == "v5-asymmetric-multi")
    return _fixture_source(case)


def _previous_context(count: int, *, long_script: bool = False) -> list[Json]:
    scripts = [b"", b"\x51" * (253 if long_script else 3)]
    return [{"value": 41 + index * 10_000_003, "scriptPubKey": scripts[index % len(scripts)].hex()}
            for index in range(count)]


def _ordinary_request(identifier: str, root: Path, hash_type: int, *, job: int, occurrence: int = 0,
                      previous: list[Json] | None = None) -> Json:
    source, start, limit = _asymmetric_source(root)
    tx = reference.parse(source, start, limit)
    if reference.classification(tx) != "ordinary":
        _fail("asymmetric authored source no longer has ordinary transparent inputs")
    previous = _previous_context(len(tx.inputs), long_script=True) if previous is None else previous
    return _base_request(identifier, source[start:limit], "signature", {
        "target": "transparent", "inputIndex": 1, "hashType": hash_type, "previousOutputs": previous,
    }, job=job, occurrence=occurrence, request=17, source=source, start=start, limit=limit)


def hash_type_cases(root: Path) -> list[Json]:
    """All 250 undefined byte tags, plus JSON integer-width/type boundary witnesses."""
    rows = []
    legal = {1, 2, 3, 0x81, 0x82, 0x83}
    for tag in range(256):
        if tag in legal:
            continue
        identifier = f"zip244-invalid-hash-tag-{tag:03d}"
        request = _ordinary_request(identifier, root, tag, job=10_000 + tag)
        rows.append(_fixture(identifier, "zip244-invalid-hash-tags", request,
                             expected_refusal={"kind": "context", "code": "undefined-hash-type"},
                             metadata={"hashType": tag}))
    if len(rows) != 250:
        _fail("invalid hash-type sweep is not all 250 undefined bytes")
    unusual = (("negative", -1), ("byte-overflow", 256), ("u32-overflow", 1 << 32),
               ("json-boolean", True), ("json-float", 1.5))
    for offset, (label, value) in enumerate(unusual):
        identifier = f"zip244-hash-type-{label}"
        request = _ordinary_request(identifier, root, value, job=20_000 + offset)
        native = ({"expectation": "inapplicable", "predicate": "JSON lexical/type edge"}
                  if label in ("json-boolean", "json-float") else None)
        rows.append(_fixture(identifier, "zip244-unusual-json-integers", request,
                             expected_refusal={"kind": "context", "code": "hash-type-width"},
                             metadata={"hashType": value}, native=native))
    return rows


def context_refusal_cases(root: Path) -> list[Json]:
    """Invalid indexes and whole-context shape errors are observer preconditions."""
    rows = []
    for label, index in (("negative", -1), ("past-last", 2), ("json-boolean", True)):
        identifier = f"zip244-invalid-input-index-{label}"
        request = _ordinary_request(identifier, root, 1, job=21_000 + len(rows))
        request["signing"]["inputIndex"] = index
        native = ({"expectation": "inapplicable", "predicate": "JSON boolean is not an integer"}
                  if label == "json-boolean" else None)
        rows.append(_fixture(identifier, "zip244-invalid-context", request,
                             expected_refusal={"kind": "context", "code": "input-index"},
                             metadata={"inputIndex": index}, native=native))
    identifier = "zip244-invalid-previous-output-count"
    request = _ordinary_request(identifier, root, 1, job=21_010)
    request["signing"]["previousOutputs"].pop()
    rows.append(_fixture(identifier, "zip244-invalid-context", request,
                         expected_refusal={"kind": "context", "code": "previous-output-count"},
                         metadata={"expectedPreviousOutputCount": 2, "actualPreviousOutputCount": 1}))
    return rows

def signing_mode_cases(root: Path) -> list[Json]:
    """All legal modes at a nonzero input with a corresponding SINGLE output."""
    vector = zebra_vectors(root)[5]
    tx = reference.parse(vector["tx"])
    if vector["transparentInput"] != 1 or len(tx.outputs) <= 1 or len(tx.inputs) != len(vector["previousOutputs"]):
        _fail("vector 5 no longer supplies the nonzero-input legal-mode witness")
    rows = []
    for label, _, hash_type in _SLOT_TYPES:
        if vector["slots"][label] is None:
            _fail(f"vector 5 no longer supplies {label}")
        identifier = f"zip244-mode-nonzero-{label}"
        signing = {"target": "transparent", "inputIndex": 1, "hashType": hash_type,
                   "previousOutputs": vector["previousOutputs"]}
        request = _base_request(identifier, vector["tx"], "signature", signing,
                                job=25_000 + len(rows), request=5)
        rows.append(_fixture(identifier, "zip244-signing-modes", request,
                             metadata={"mode": label, "inputIndex": 1, "correspondingOutput": 1,
                                       "sequenceCommitted": not bool(hash_type & 0x80)},
                             native={"expectation": "success", "kind": "zebra-production"}))
    return rows


def previous_output_cases(root: Path) -> list[Json]:
    """Commitment-context witnesses for script framing and P2SH outer-script selection."""
    vector = zebra_vectors(root)[5]
    rows = []
    for width in (252, 253):
        previous = [{"value": 101, "scriptPubKey": ""},
                    {"value": 202, "scriptPubKey": (b"\x51" * width).hex()}]
        identifier = f"zip244-previous-script-compact-{width}"
        request = _base_request(identifier, vector["tx"], "signature", {
            "target": "transparent", "inputIndex": 1, "hashType": 1, "previousOutputs": previous,
        }, job=26_000 + len(rows), request=5)
        rows.append(_fixture(identifier, "zip244-previous-output-framing", request,
                             metadata={"scriptPubKeyLength": width, "compactSizeLength": 1 if width == 252 else 3,
                                       "includesEmptyUnselectedScript": True},
                             native={"expectation": "success", "kind": "zebra-production"}))
    outer = b"\xa9\x14" + bytes(range(20)) + b"\x87"
    redeem = b"\x52\x21" + b"\x11" * 33 + b"\x21" + b"\x22" * 33 + b"\x52\xae"
    previous = [{"value": 101, "scriptPubKey": ""}, {"value": 202, "scriptPubKey": outer.hex()}]
    identifier = "zip244-p2sh-outer-scriptpubkey"
    request = _base_request(identifier, vector["tx"], "signature", {
        "target": "transparent", "inputIndex": 1, "hashType": 1, "previousOutputs": previous,
    }, job=26_002, request=5)
    rows.append(_fixture(identifier, "zip244-script-distinction", request,
                         metadata={"outerScriptPubKey": outer.hex(), "redeemScript": redeem.hex(),
                                   "scriptCode": (b"\x51" + redeem).hex(),
                                   "expectedRelation": "selected-input-commits-outer-scriptpubkey"},
                         native={"expectation": "success", "kind": "zebra-production"}))
    return rows


def shielded_signature_cases(root: Path) -> list[Json]:
    """Shielded signatures bind whole contexts while retaining no selected input."""
    rows = []
    asymmetric = next(item for item in _v5_fixture_cases(root) if item["id"] == "v5-asymmetric-multi")
    for case, target in (
        (asymmetric, "ordinary-with-transparent-inputs"),
        (next(item for item in _v5_fixture_cases(root) if item["id"] == "v5-presence-all-absent"), "no-inputs"),
        (next(item for item in _v5_fixture_cases(root)
              if item["id"] == "v5-presence-sapling-output-only-zero-balance"), "sapling-output-only"),
        (next(item for item in _v5_fixture_cases(root) if item["id"] == "v5-presence-orchard-only"), "orchard-action-binding"),
    ):
        source, start, limit = _fixture_source(case)
        tx = reference.parse(source, start, limit)
        previous = _previous_context(len(tx.inputs), long_script=True) if reference.classification(tx) == "ordinary" else []
        identifier = f"zip244-shielded-{target}"
        request = _base_request(identifier, source[start:limit], "signature", {
            "target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": previous,
        }, job=27_000 + len(rows), request=77, source=source, start=start, limit=limit)
        rows.append(_fixture(identifier, "zip244-shielded-source-shapes", request,
                             metadata={"useSite": target, "previousOutputCount": len(previous)}))
    for number in (1, 2, 3):
        vector = zebra_vectors(root)[number]
        identifier = f"zip244-shielded-coinbase-{number}"
        request = _base_request(identifier, vector["tx"], "signature", {
            "target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": [],
        }, job=27_100 + number, request=number)
        rows.append(_fixture(identifier, "zip244-shielded-source-shapes", request,
                             metadata={"useSite": "coinbase", "vector": number, "previousOutputCount": 0}))
    return rows


def source_corpus(root: Path) -> list[Json]:
    """Raw, bounded V5 inputs covering presence, order, offsets, and scalar domains."""
    selected_families = {"presence", "indexing", "order-association", "scalars", "trailing", "proof-length"}
    rows = []
    for case in _v5_fixture_cases(root):
        source_classification = case.get("expected", {}).get("classification")
        if case.get("family") not in selected_families or source_classification not in ("exact", "prefix", "trailing"):
            continue
        source, start, limit = _fixture_source(case)
        exact_limit = case["expected"]["source"]["stop"] if source_classification == "trailing" else limit
        identifier = f"zip244-raw-{case['id']}"
        request = _base_request(identifier, source[start:exact_limit], "txid", None, job=30_000 + len(rows),
                                source=source, start=start, limit=exact_limit)
        rows.append(_fixture(identifier, "zip244-raw-corpus", request,
                             metadata={"v5Case": case["id"], "sourceClassification": source_classification,
                                       "originalLimit": limit, "provenance": case["provenance"]}))
    if not rows:
        _fail("no authored V5 raw corpus entries were selected")
    return rows


def trailing_refusal_cases(root: Path) -> list[Json]:
    """Exact source endpoints reject bytes remaining after the bounded V5 value."""
    rows = []
    for case in _v5_fixture_cases(root):
        if case.get("expected", {}).get("classification") != "trailing":
            continue
        source, start, limit = _fixture_source(case)
        identifier = f"zip244-trailing-{case['id']}"
        request = _base_request(identifier, source[start:limit], "txid", None, job=31_000 + len(rows),
                                source=source, start=start, limit=limit)
        rows.append(_fixture(identifier, "zip244-trailing-source", request,
                             expected_refusal={"kind": "wire", "code": "trailing-bytes"},
                             metadata={"v5Case": case["id"], "sourceStop": case["expected"]["source"]["stop"],
                                       "originalLimit": limit},
                             native={"expectation": "refused", "kind": "source-fidelity", "code": "trailing-bytes"}))
    if not rows:
        _fail("raw V5 fixtures lack a trailing-byte control")
    return rows

def _noncanonical_compact_source(field: str) -> bytes:
    """Return a complete V5 source with only ``field`` encoded as ``fd 00 00``."""
    header = (reference.V5_VERSION_WORD.to_bytes(4, "little")
              + reference.V5_GROUP_ID.to_bytes(4, "little") + bytes(12))
    overlong_zero = b"\xfd\x00\x00"
    if field == "transparent-input-count":
        return header + overlong_zero + bytes(4)
    if field == "transparent-output-count":
        return header + b"\x00" + overlong_zero + bytes(3)
    if field == "transparent-input-script-length":
        return header + b"\x01" + bytes(36) + overlong_zero + bytes(8)
    if field == "transparent-output-script-length":
        return header + b"\x00\x01" + bytes(8) + overlong_zero + bytes(3)
    if field == "sapling-spend-count":
        return header + bytes(2) + overlong_zero + bytes(2)
    if field == "sapling-output-count":
        return header + bytes(3) + overlong_zero + b"\x00"
    if field == "orchard-action-count":
        return header + bytes(4) + overlong_zero
    if field == "orchard-proof-length":
        return (header + bytes(4) + b"\x01" + bytes(820) + bytes(41) + overlong_zero
                + bytes(128))
    _fail(f"unknown noncanonical CompactSize field {field}")


def noncanonical_compact_cases(root: Path) -> list[Json]:
    """Static source refusals for every V5 CompactSize count or variable-length field."""
    del root
    fields = (
        ("transparent-input-count", "txid"),
        ("transparent-output-count", "authorization"),
        ("transparent-input-script-length", "signature"),
        ("transparent-output-script-length", "txid"),
        ("sapling-spend-count", "authorization"),
        ("sapling-output-count", "signature"),
        ("orchard-action-count", "txid"),
        ("orchard-proof-length", "authorization"),
    )
    rows = []
    for index, (field, operation) in enumerate(fields):
        identifier = f"zip244-noncanonical-compact-{field}"
        signing = ({"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": []}
                   if operation == "signature" else None)
        request = _base_request(identifier, _noncanonical_compact_source(field), operation, signing,
                                job=60_000 + index,
                                request=60_000 + index if signing is not None else None)
        row = _fixture(
            identifier, "zip244-noncanonical-compact", request,
            expected_refusal={"kind": "source", "code": "noncanonical-compact"},
            metadata={"compactField": field, "canonicalEncoding": "00",
                      "noncanonicalEncoding": "fd0000",
                      "leanReaderError": "nonCanonical",
                      "leanProbeRefusal": {"kind": "wire", "code": "malformed"}},
            native={"expectation": "inapplicable"})
        rows.append(row)
    return rows


def _flip(source: bytes, offset: int) -> bytes:
    changed = bytearray(source)
    changed[offset] ^= 1
    return bytes(changed)


def mutation_cases(root: Path) -> list[Json]:
    """Distinguishing effect/auth/context mutations with independently recomputed roots."""
    import v5_cases
    source, start, limit = _asymmetric_source(root)
    view = v5_cases.parse_v5(source, start, limit)
    rows = []

    def append(identifier: str, family: str, changed: bytes, operation: str, signing: Json | None,
               relation: str, location: int) -> None:
        request = _base_request(identifier, changed[start:limit], operation, signing, job=40_000 + len(rows),
                                source=changed, start=start, limit=limit)
        rows.append(_fixture(identifier, family, request, metadata={"baseline": "v5-asymmetric-multi",
            "changedOffset": location, "expectedRelation": relation}))

    previous = _previous_context(len(view["transparent"]["inputs"]), long_script=True)
    for pool, item_key, label, boundaries in (
        ("sapling", "outputs", "sapling-ciphertext", (51, 52, 563, 564, 579)),
        ("orchard", "actions", "orchard-ciphertext", (51, 52, 563, 564, 579)),
    ):
        ciphertext = view[pool][item_key][0]["encryptedCiphertext"]
        base = ciphertext["location"][0]
        for boundary in boundaries:
            identifier = f"zip244-{label}-{boundary:03d}"
            append(identifier, "zip244-ciphertext-boundaries", _flip(source, base + boundary), "txid", None,
                   "txid-changes", base + boundary)
    script_offset = view["transparent"]["inputs"][0]["scriptSig"]["location"][0]
    append("zip244-script-sig-auth-only", "zip244-auth-exclusions", _flip(source, script_offset), "txid", None,
           "txid-unchanged-auth-changes", script_offset)
    proof_offset = view["sapling"]["spends"][0]["proof"]["location"][0]
    append("zip244-sapling-proof-auth-only", "zip244-auth-exclusions", _flip(source, proof_offset), "txid", None,
           "txid-unchanged-auth-changes", proof_offset)
    for identifier, field in (
        ("zip244-sapling-spend-authsig-auth-only", view["sapling"]["spends"][0]["spendAuthSig"]),
        ("zip244-sapling-output-proof-auth-only", view["sapling"]["outputs"][0]["proof"]),
        ("zip244-sapling-binding-auth-only", view["sapling"]["bindingSig"]),
        ("zip244-orchard-action-authsig-auth-only", view["orchard"]["actions"][0]["spendAuthSig"]),
        ("zip244-orchard-binding-auth-only", view["orchard"]["bindingSig"]),
    ):
        offset = field["location"][0]
        append(identifier, "zip244-auth-exclusions", _flip(source, offset), "txid", None,
               "txid-unchanged-auth-changes", offset)
    proof_length = view["orchard"]["proofLength"]["location"]
    auth_request = _base_request("zip244-orchard-proof-length-excluded", source[start:limit], "authorization", None,
                                 job=40_100, source=source, start=start, limit=limit)
    rows.append(_fixture("zip244-orchard-proof-length-excluded", "zip244-auth-framing", auth_request,
                         metadata={"excludedWireLocation": proof_length,
                                   "expectedRelation": "orchard-auth-input-excludes-proof-length-CompactSize"}))
    orchard_proof_offset = view["orchard"]["proof"]["location"][0]
    append("zip244-orchard-proof-auth-only", "zip244-auth-exclusions", _flip(source, orchard_proof_offset), "txid", None,
           "txid-unchanged-auth-changes-proof-length-excluded", orchard_proof_offset)
    output_offset = view["transparent"]["outputs"][0]["value"]["location"][0]
    append("zip244-transparent-output-effect", "zip244-effect-inclusions", _flip(source, output_offset), "txid", None,
           "txid-changes-auth-unchanged", output_offset)
    # Context substitutions are legitimate distinct raw computations, not source claims.
    changed_context = deepcopy(previous)
    changed_context[0]["value"] += 1
    context_request = _ordinary_request("zip244-unselected-context-nonacp", root, 1, job=41_000,
                                        previous=changed_context)
    rows.append(_fixture("zip244-unselected-context-nonacp", "zip244-context-substitution", context_request,
                         metadata={"expectedRelation": "signature-changes-non-ACP", "changedPreviousIndex": 0}))
    acp_request = _ordinary_request("zip244-unselected-context-acp", root, 0x81, job=41_001,
                                    previous=changed_context)
    rows.append(_fixture("zip244-unselected-context-acp", "zip244-context-substitution", acp_request,
                         metadata={"expectedRelation": "signature-preserves-unselected-ACP", "changedPreviousIndex": 0}))
    changed_script = deepcopy(previous)
    changed_script[0]["scriptPubKey"] = "51"
    script_request = _ordinary_request("zip244-unselected-script-nonacp", root, 1, job=41_010,
                                       previous=changed_script)
    rows.append(_fixture("zip244-unselected-script-nonacp", "zip244-context-substitution", script_request,
                         metadata={"expectedRelation": "signature-changes-non-ACP", "changedPreviousIndex": 0,
                                   "changedField": "scriptPubKey"}))
    selected_context = deepcopy(previous)
    selected_context[1]["value"] += 1
    selected_request = _ordinary_request("zip244-selected-context-acp", root, 0x81, job=41_011,
                                         previous=selected_context)
    rows.append(_fixture("zip244-selected-context-acp", "zip244-context-substitution", selected_request,
                         metadata={"expectedRelation": "signature-changes-selected-ACP", "changedPreviousIndex": 1}))
    # A source occurrence is part of request association even when its selected bytes agree.
    embedded = next(item for item in _v5_fixture_cases(root) if item["id"] == "v5-nonzero-start-bounded-prefix")
    embedded_source, embedded_start, embedded_limit = _fixture_source(embedded)
    identifier = "zip244-nonzero-source-occurrence"
    request = _base_request(identifier, embedded_source[embedded_start:embedded_limit], "txid", None,
                            job=41_002, occurrence=9, source=embedded_source,
                            start=embedded_start, limit=embedded_limit)
    rows.append(_fixture(identifier, "zip244-source-occurrence", request,
                         metadata={"expectedRelation": "same-selected-wire-distinct-source-occurrence",
                                   "companionOccurrence": 0}))
    return rows


def typed_native_cases(root: Path) -> list[Json]:
    """Separate raw-reference success from grounded Zebra typed-reader eligibility."""
    rows = []
    for case in _v5_fixture_cases(root):
        native = case.get("native")
        if (case.get("expected", {}).get("classification") == "trailing"
                or not isinstance(native, dict) or native.get("expectation") not in ("success", "refused")):
            continue
        source, start, limit = _fixture_source(case)
        identifier = f"zip244-native-domain-{case['id']}"
        request = _base_request(identifier, source[start:limit], "txid", None, job=50_000 + len(rows),
                                source=source, start=start, limit=limit)
        expected_native = {"expectation": native["expectation"],
                           "predicate": native.get("basis"), "source": native.get("source")}
        if native["expectation"] == "refused":
            expected_native["kind"] = "typed-reader"
        result = _fixture(identifier, "zip244-native-domain", request,
                          metadata={"nativePredicate": native.get("basis"),
                                    "nativeSource": native.get("source"),
                                    "v5Case": case["id"]},
                          native=expected_native)
        # All entries have a valid raw bounded construction; native refusal is not a
        # reference refusal and must never be presented as a hash rejection.
        rows.append(result)
    positives = [item for item in rows if item["native"]["expectation"] == "success"]
    exclusions = [item for item in rows if item["native"]["expectation"] == "refused"]
    if not positives or not exclusions:
        _fail("typed native qualification lacks valid positives or grounded exclusions")
    return rows



def signed_previous_output_cases(root: Path) -> list[Json]:
    """Signed i64 previous-output requirements with an independent obligation registry."""
    return signed_values.signed_value_cases(root)


def qualification_cases(root: Path) -> list[Json]:
    """Flat fixture API consumed by qualification: literals, refusals, raw and mutation families."""
    rows = literal_cases(root) + invalid_single_cases(root) + hash_type_cases(root) + context_refusal_cases(root)
    rows += signing_mode_cases(root) + previous_output_cases(root) + shielded_signature_cases(root)
    rows += signed_previous_output_cases(root)
    rows += (source_corpus(root) + trailing_refusal_cases(root) + noncanonical_compact_cases(root)
             + mutation_cases(root) + typed_native_cases(root))
    identifiers = [item["id"] for item in rows]
    if len(identifiers) != len(set(identifiers)):
        _fail("ZIP 244 qualification fixture identifiers are not unique")
    return rows


def pin_metadata() -> Json:
    return {"revision": ZEBRA_PIN, "path": ZEBRA_VECTOR.as_posix(), "sha256": ZEBRA_VECTOR_SHA256,
            "positiveLiteralCount": 60, "invalidSingleCount": 6, "invalidHashTagCount": 250}
