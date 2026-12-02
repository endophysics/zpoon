"""Independent signed previous-output requirements for ZIP 244.

This module owns the required signed-value cells and their semantic checks.  It
never consults ``zip244_cases.qualification_cases``: callers may assemble that
flat list, but cannot use it to elect or weaken this obligation set.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
from typing import Any, Mapping

import v5_cases
import zip244_reference as reference

Json = dict[str, Any]

MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1
SIGNED_SOURCE_SHA256 = "988f5c522bf2a0fb62af867cc222f41ab4bf3c35abe348d7dab836f2c2442c9f"
SIGNED_SOURCE_LIMIT = 12_198


@dataclass(frozen=True)
class SignedValueObligation:
    """One immutable signed previous-output semantic obligation."""

    identifier: str
    target: str
    hash_type: int | None
    unselected: object
    selected: object
    surface: str
    changed_ordinal: str
    aggregate_committed: bool
    reference_refusal: tuple[str, str] | None = None
    lean_refusal: tuple[str, str] | None = None
    complete_vector: bool = False


SIGNED_VALUE_OBLIGATIONS = (
    SignedValueObligation("zip244-signed-all-selected-min", "transparent", 1, 41, MIN_I64,
                          "ordinary-all", "selected", True),
    SignedValueObligation("zip244-signed-all-selected-negative-one", "transparent", 1, 41, -1,
                          "ordinary-all", "selected", True),
    SignedValueObligation("zip244-signed-all-selected-zero", "transparent", 1, 41, 0,
                          "ordinary-all", "selected", True),
    SignedValueObligation("zip244-signed-all-selected-one", "transparent", 1, 41, 1,
                          "ordinary-all", "selected", True),
    SignedValueObligation("zip244-signed-all-selected-max", "transparent", 1, 41, MAX_I64,
                          "ordinary-all", "selected", True),
    SignedValueObligation("zip244-signed-all-unselected-min", "transparent", 1, MIN_I64, 41,
                          "ordinary-all", "unselected", True),
    SignedValueObligation("zip244-signed-all-unselected-negative-one", "transparent", 1, -1, 41,
                          "ordinary-all", "unselected", True),
    SignedValueObligation("zip244-signed-all-unselected-zero", "transparent", 1, 0, 41,
                          "ordinary-all", "unselected", True),
    SignedValueObligation("zip244-signed-all-unselected-one", "transparent", 1, 1, 41,
                          "ordinary-all", "unselected", True),
    SignedValueObligation("zip244-signed-all-unselected-max", "transparent", 1, MAX_I64, 41,
                          "ordinary-all", "unselected", True),
    SignedValueObligation("zip244-signed-shielded-aggregate-min", "shielded", None, MIN_I64, 41,
                          "shielded-aggregate", "unselected", True),
    SignedValueObligation("zip244-signed-shielded-aggregate-negative-one", "shielded", None, -1, 41,
                          "shielded-aggregate", "unselected", True),
    SignedValueObligation("zip244-signed-shielded-aggregate-zero", "shielded", None, 0, 41,
                          "shielded-aggregate", "unselected", True),
    SignedValueObligation("zip244-signed-shielded-aggregate-one", "shielded", None, 1, 41,
                          "shielded-aggregate", "unselected", True),
    SignedValueObligation("zip244-signed-shielded-aggregate-max", "shielded", None, MAX_I64, 41,
                          "shielded-aggregate", "unselected", True),
    SignedValueObligation("zip244-signed-acp-unselected-baseline", "transparent", 0x81, 41, 41,
                          "anyonecanpay-complete-vector", "unselected", False, complete_vector=True),
    SignedValueObligation("zip244-signed-acp-unselected-min", "transparent", 0x81, MIN_I64, 41,
                          "anyonecanpay-complete-vector", "unselected", False, complete_vector=True),
    SignedValueObligation("zip244-signed-acp-unselected-negative-one", "transparent", 0x81, -1, 41,
                          "anyonecanpay-complete-vector", "unselected", False, complete_vector=True),
    SignedValueObligation("zip244-signed-acp-unselected-zero", "transparent", 0x81, 0, 41,
                          "anyonecanpay-complete-vector", "unselected", False, complete_vector=True),
    SignedValueObligation("zip244-signed-acp-unselected-one", "transparent", 0x81, 1, 41,
                          "anyonecanpay-complete-vector", "unselected", False, complete_vector=True),
    SignedValueObligation("zip244-signed-acp-unselected-max", "transparent", 0x81, MAX_I64, 41,
                          "anyonecanpay-complete-vector", "unselected", False, complete_vector=True),
    SignedValueObligation("zip244-signed-all-selected-below-min", "transparent", 1, 41, MIN_I64 - 1,
                          "ordinary-all", "selected", True, ("context", "previous-output-value")),
    SignedValueObligation("zip244-signed-all-unselected-below-min", "transparent", 1, MIN_I64 - 1, 41,
                          "ordinary-all", "unselected", True, ("context", "previous-output-value")),
    SignedValueObligation("zip244-signed-shielded-aggregate-below-min", "shielded", None, MIN_I64 - 1, 41,
                          "shielded-aggregate", "unselected", True, ("context", "previous-output-value")),
    SignedValueObligation("zip244-signed-acp-unselected-below-min", "transparent", 0x81, MIN_I64 - 1, 41,
                          "anyonecanpay-complete-vector", "unselected", False,
                          ("context", "previous-output-value"), complete_vector=True),
    SignedValueObligation("zip244-signed-all-selected-above-max", "transparent", 1, 41, MAX_I64 + 1,
                          "ordinary-all", "selected", True, ("context", "previous-output-value")),
    SignedValueObligation("zip244-signed-all-unselected-above-max", "transparent", 1, MAX_I64 + 1, 41,
                          "ordinary-all", "unselected", True, ("context", "previous-output-value")),
    SignedValueObligation("zip244-signed-shielded-aggregate-above-max", "shielded", None, MAX_I64 + 1, 41,
                          "shielded-aggregate", "unselected", True, ("context", "previous-output-value")),
    SignedValueObligation("zip244-signed-acp-unselected-above-max", "transparent", 0x81, MAX_I64 + 1, 41,
                          "anyonecanpay-complete-vector", "unselected", False,
                          ("context", "previous-output-value"), complete_vector=True),
    SignedValueObligation("zip244-signed-json-boolean", "transparent", 1, 41, True,
                          "ordinary-all", "selected", True, ("context", "previous-output-value"),
                          ("protocol", "malformed-request")),
    SignedValueObligation("zip244-signed-json-fraction", "transparent", 1, 41, 1.5,
                          "ordinary-all", "selected", True, ("context", "previous-output-value"),
                          ("protocol", "malformed-request")),
)
SIGNED_VALUE_CASE_IDS = tuple(item.identifier for item in SIGNED_VALUE_OBLIGATIONS)
_OBLIGATIONS = {item.identifier: item for item in SIGNED_VALUE_OBLIGATIONS}
SIGNED_VALUE_PAIRS = (
    ("zip244-signed-acp-unselected-baseline", "zip244-signed-acp-unselected-min", True),
    ("zip244-signed-acp-unselected-baseline", "zip244-signed-acp-unselected-negative-one", True),
    ("zip244-signed-acp-unselected-baseline", "zip244-signed-acp-unselected-zero", True),
    ("zip244-signed-acp-unselected-baseline", "zip244-signed-acp-unselected-one", True),
    ("zip244-signed-acp-unselected-baseline", "zip244-signed-acp-unselected-max", True),
)


class SignedValueError(ValueError):
    """The signed previous-output corpus or an observed result is incomplete."""


@dataclass(frozen=True)
class NativePolicy:
    """One actual Zebra observer policy decision, separate from raw ZIP 244 validity."""

    applicable: bool
    refusal: tuple[str, str] | None
    basis: str

    def declaration(self) -> Json:
        if not self.applicable:
            return {"expectation": "inapplicable"}
        if self.refusal is None:
            return {"expectation": "success", "kind": "zebra-production"}
        return {"expectation": "refused", "kind": self.refusal[0], "code": self.refusal[1]}


def _fail(detail: str) -> None:
    raise SignedValueError(detail)


def _source(root: Path) -> tuple[bytes, int, int]:
    authored = next((case for case in v5_cases.cases(root) if case["id"] == "v5-asymmetric-multi"), None)
    if authored is None:
        _fail("required ordinary two-input source is absent")
    supplied = authored["input"]
    source = bytes.fromhex(supplied["sourceHex"])
    start, limit = supplied["start"], supplied["limit"]
    view = reference.parse(source, start, limit)
    if (hashlib.sha256(source).hexdigest() != SIGNED_SOURCE_SHA256 or start != 0
            or limit != SIGNED_SOURCE_LIMIT or len(source) != SIGNED_SOURCE_LIMIT
            or reference.classification(view) != "ordinary" or len(view.inputs) != 2
            or len(view.outputs) != 1):
        _fail("required signed source anchor or ordinary two-input shape changed")
    return source, start, limit


def _obligation(case: Json) -> SignedValueObligation:
    identifier = case.get("id")
    if not isinstance(identifier, str) or identifier not in _OBLIGATIONS:
        _fail("signed policy requested for an unknown cell")
    return _OBLIGATIONS[identifier]


def _signing(obligation: SignedValueObligation) -> Json:
    index = 1 if obligation.target == "transparent" else None
    return {"target": obligation.target, "inputIndex": index, "hashType": obligation.hash_type,
            "previousOutputs": [
                {"value": obligation.unselected, "scriptPubKey": "51"},
                {"value": obligation.selected, "scriptPubKey": "5253"},
            ]}


def _metadata(obligation: SignedValueObligation) -> Json:
    changed = obligation.selected if obligation.changed_ordinal == "selected" else obligation.unselected
    result: Json = {"surface": obligation.surface, "changedOrdinal": obligation.changed_ordinal,
                    "changedValue": changed, "aggregateCommitted": obligation.aggregate_committed,
                    "selectedCommitted": obligation.target == "transparent",
                    "completeVectorChecked": obligation.complete_vector}
    if obligation.reference_refusal is not None:
        result["beforePrimitiveDispatch"] = True
    if obligation.lean_refusal is not None:
        result["leanParserRefusal"] = {"kind": obligation.lean_refusal[0], "code": obligation.lean_refusal[1]}
    return result


def _request(obligation: SignedValueObligation, source: bytes, start: int, limit: int, job: int) -> Json:
    return {"id": obligation.identifier, "job": job, "occurrence": 0, "request": job,
            "sourceHex": source.hex(), "start": start, "limit": limit,
            "operation": "signature", "signing": _signing(obligation)}


def _domain(answer: Json) -> Json:
    return {"rootStage": answer["tree"]["stage"], "personalization": answer["tree"]["personalization"]}


def _native_policy(obligation: SignedValueObligation) -> NativePolicy:
    values = (obligation.unselected, obligation.selected)
    if any(type(value) is not int or not MIN_I64 <= value <= MAX_I64 for value in values):
        return NativePolicy(False, None, "outside the native typed i64 JSON envelope")
    if any(value < 0 or value > 21_000_000 * 100_000_000 for value in values):
        return NativePolicy(True, ("observer-precondition", "previous-output-value"),
                            "typed i64 value is not a Zebra non-negative monetary amount")
    return NativePolicy(True, None, "typed i64 non-negative monetary value reaches Zebra ZIP 244 observer")


def _strict_equal(actual: object, expected: object, label: str) -> None:
    if type(actual) is not type(expected):
        _fail(f"{label}: type differs")
    if isinstance(expected, dict):
        if set(actual) != set(expected):
            _fail(f"{label}: key set differs")
        for key in expected:
            _strict_equal(actual[key], expected[key], f"{label}.{key}")
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            _fail(f"{label}: length differs")
        for index, (left, right) in enumerate(zip(actual, expected, strict=True)):
            _strict_equal(left, right, f"{label}[{index}]")
    elif actual != expected:
        _fail(f"{label}: value differs")


def _check_signing(case: Json, obligation: SignedValueObligation) -> None:
    request = case.get("request")
    if not isinstance(request, dict):
        _fail(f"{obligation.identifier}: request is absent")
    _strict_equal(request.get("signing"), _signing(obligation), f"{obligation.identifier}.signing")


def _fixture(obligation: SignedValueObligation, source: bytes, start: int, limit: int, job: int) -> Json:
    request = _request(obligation, source, start, limit, job)
    policy = _native_policy(obligation)
    row: Json = {"id": obligation.identifier, "family": "zip244-signed-previous-outputs",
                 "request": request, "native": policy.declaration(), "metadata": _metadata(obligation)}
    if obligation.reference_refusal is not None:
        row["expectedRefusal"] = {"kind": obligation.reference_refusal[0],
                                  "code": obligation.reference_refusal[1]}
        return row
    answer = reference.evaluate(request)
    row["expected"] = {"classification": answer["classification"], "domain": _domain(answer),
                       "digest": answer["digest"]}
    return row


def native_policy_details(case: Json, expected: Json | tuple[str, str]) -> NativePolicy:
    """Resolve actual native policy from an immutable, type-checked cell record."""
    del expected
    obligation = _obligation(case)
    _check_signing(case, obligation)
    return _native_policy(obligation)


def native_policy(case: Json, expected: Json | tuple[str, str]) -> Json:
    """Return the exact independently resolved native declaration for one signed cell."""
    obligation = _obligation(case)
    policy = native_policy_details(case, expected)
    declaration = policy.declaration()
    _strict_equal(case.get("native"), declaration, f"{obligation.identifier}.native")
    return declaration


def lean_refusal(case: Json, reference_refusal: tuple[str, str]) -> tuple[str, str]:
    """Translate only actual bool/fraction parser inputs after strict cell binding."""
    obligation = _obligation(case)
    _check_signing(case, obligation)
    if reference_refusal != obligation.reference_refusal:
        _fail(f"{obligation.identifier}: reference refusal boundary differs")
    if obligation.lean_refusal is None:
        return reference_refusal
    value = _signing(obligation)["previousOutputs"][1]["value"]
    if type(value) not in (bool, float):
        _fail(f"{obligation.identifier}: parser translation lacks a malformed JSON input")
    return obligation.lean_refusal


def signed_value_cases(root: Path) -> list[Json]:
    """Return every independently required signed previous-output cell."""
    source, start, limit = _source(root)
    rows = [_fixture(obligation, source, start, limit, 70_000 + index)
            for index, obligation in enumerate(SIGNED_VALUE_OBLIGATIONS)]
    if tuple(case["id"] for case in rows) != SIGNED_VALUE_CASE_IDS:
        _fail("signed previous-output case IDs differ from the independent registry")
    return rows


def _message(answer: Json, child: int) -> bytes:
    return bytes.fromhex(answer["tree"]["children"][1]["children"][child]["input"])


def _expected_amounts(obligation: SignedValueObligation) -> bytes:
    return b"".join(value.to_bytes(8, "little", signed=True)
                    for value in (obligation.unselected, obligation.selected))


def _expected_selected(source: bytes, start: int, limit: int,
                       obligation: SignedValueObligation) -> bytes:
    if obligation.target == "shielded":
        return b""
    tx = reference.parse(source, start, limit)
    script = bytes.fromhex("5253")
    return (tx.inputs[1].outpoint + obligation.selected.to_bytes(8, "little", signed=True)
            + bytes((len(script),)) + script + tx.inputs[1].sequence)


def _reference_refusal(request: Json) -> tuple[str, str]:
    try:
        reference.evaluate(request)
    except reference.ReferenceError as refusal:
        return refusal.kind, refusal.code
    _fail(f"{request['id']}: signed refusal unexpectedly constructed a digest")


def validate_signed_value_cases(root: Path, by_id: Mapping[str, Json]) -> dict[str, Json]:
    """Fail closed against the immutable signed value × mode × ordinal registry."""
    missing = set(SIGNED_VALUE_CASE_IDS) - set(by_id)
    if missing:
        _fail(f"missing signed previous-output cells {sorted(missing)}")
    source, start, limit = _source(root)
    report: dict[str, Json] = {}
    for index, obligation in enumerate(SIGNED_VALUE_OBLIGATIONS):
        case = by_id[obligation.identifier]
        if case.get("family") != "zip244-signed-previous-outputs":
            _fail(f"{obligation.identifier}: signed family differs")
        request = _request(obligation, source, start, limit, 70_000 + index)
        actual_request = case.get("request")
        if not isinstance(actual_request, dict):
            _fail(f"{obligation.identifier}: request is absent")
        job = actual_request.get("job")
        if type(job) is not int or job < 0:
            _fail(f"{obligation.identifier}.request.job: nonnegative integer required")
        request["job"] = job
        _strict_equal(actual_request, request, f"{obligation.identifier}.request")
        _strict_equal(case.get("metadata"), _metadata(obligation), f"{obligation.identifier}.metadata")
        policy = _native_policy(obligation)
        _strict_equal(case.get("native"), policy.declaration(), f"{obligation.identifier}.native")
        if obligation.reference_refusal is not None:
            expected_refusal = {"kind": obligation.reference_refusal[0],
                                "code": obligation.reference_refusal[1]}
            _strict_equal(case.get("expectedRefusal"), expected_refusal,
                          f"{obligation.identifier}.expectedRefusal")
            observed_refusal = _reference_refusal(request)
            if observed_refusal != obligation.reference_refusal:
                _fail(f"{obligation.identifier}: reference refusal differs")
            translated = lean_refusal(case, observed_refusal)
            expected_lean = obligation.lean_refusal or obligation.reference_refusal
            if translated != expected_lean:
                _fail(f"{obligation.identifier}: Lean refusal translation differs")
            report[obligation.identifier] = {"native": policy.declaration(),
                                              "referenceRefusal": list(observed_refusal),
                                              "leanRefusal": list(translated)}
            continue
        if "expectedRefusal" in case:
            _fail(f"{obligation.identifier}: valid i64 value is marked refused")
        answer = reference.evaluate(request)
        expected = {"classification": answer["classification"], "domain": _domain(answer),
                    "digest": answer["digest"]}
        _strict_equal(case.get("expected"), expected, f"{obligation.identifier}.expected")
        amounts, selected = _message(answer, 1), _message(answer, 5)
        if amounts != (_expected_amounts(obligation) if obligation.aggregate_committed else b""):
            _fail(f"{obligation.identifier}: aggregate signed i64 bytes differ")
        if selected != _expected_selected(source, start, limit, obligation):
            _fail(f"{obligation.identifier}: selected signed i64 bytes differ")
        report[obligation.identifier] = {"native": policy.declaration(),
                                          "aggregate": amounts.hex(), "selected": selected.hex()}
    return report


def validate_actual_cases(actual: Mapping[str, Json]) -> None:
    """Check ACP noninterference over the actual independently compared results."""
    for baseline, changed, preserved in SIGNED_VALUE_PAIRS:
        if baseline not in actual or changed not in actual:
            _fail(f"ACP actual comparison is missing {baseline} or {changed}")
        equal = actual[baseline].get("digest") == actual[changed].get("digest")
        if equal is not preserved:
            _fail(f"{baseline}/{changed}: ACP signed-value equality differs")
