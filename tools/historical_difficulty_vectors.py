"""Independent exact anchors for historical header-difficulty observation.

This module intentionally uses only Python integer arithmetic.  It never imports
Lean, Zebra, or the native observer; the latter is invoked only after the fixed
numeric observations below have been derived and checked here.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
from typing import Any, Iterable, Mapping, Sequence


SCHEMA_VERSION = 1
POW_LIMIT_BITS = 0x03040000
REGTEST_POW_LIMIT_BITS = 0x200F0F0F
MAINNET_POW_LIMIT_BITS = 0x1F07FFFF
TESTNET_POW_LIMIT_BITS = 0x2007FFFF
TESTNET_MINIMUM_DIFFICULTY_PARENT_HEIGHT = 299_187
TESTNET_MINIMUM_DIFFICULTY_FIRST_CANDIDATE = TESTNET_MINIMUM_DIFFICULTY_PARENT_HEIGHT + 1


@dataclass(frozen=True)
class Header:
    """A chronological retained ancestor supplied to the target relation."""

    time: int
    bits: int

    def as_json(self) -> dict[str, int]:
        return {"time": self.time, "bits": self.bits}


@dataclass(frozen=True)
class Selector:
    """A target-calculator parameter choice, not an ancestry claim."""

    kind: str
    network: str | None = None
    nu7_activation: int | None = None
    pow_limit_bits: int | None = None
    profile_path: str | None = None
    prefix_index: str | None = None

    def as_json(self) -> dict[str, Any]:
        if self.kind == "public":
            assert self.network is not None
            return {"kind": "public", "network": self.network}
        if self.kind == "configuredTestnet":
            assert self.nu7_activation is not None and self.pow_limit_bits is not None
            return {
                "kind": "configuredTestnet",
                "nu7Activation": self.nu7_activation,
                "powLimitBits": self.pow_limit_bits,
            }
        if self.kind == "profile":
            assert self.profile_path is not None
            selector: dict[str, Any] = {"kind": "profile", "profilePath": self.profile_path}
            if self.prefix_index is not None:
                selector["prefixIndex"] = self.prefix_index
            return selector
        raise ValueError(f"unknown selector kind {self.kind!r}")


@dataclass(frozen=True)
class Vector:
    """One exact target observation whose history is oldest-first."""

    id: str
    selector: Selector
    candidate_height: int
    candidate_time: int
    history: tuple[Header, ...]
    purpose: str

    def as_json(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "selector": self.selector.as_json(),
            "candidateHeight": self.candidate_height,
            "candidateTime": self.candidate_time,
            "history": [header.as_json() for header in self.history],
        }


@dataclass(frozen=True)
class ExpectedObservation:
    """Literal source and pinned-native target observations for a vector."""

    source_bits: int
    native_bits: int


@dataclass(frozen=True)
class LeanConsensus:
    """Every supplied consensus choice needed by the paired pure relation."""

    scope: str
    pow_limit_bits: int
    blossom_activation: int | None
    nu7_activation: int | None
    minimum_eligible_parent: int | None
    fixed_difficulty: bool

    def as_json(self) -> dict[str, Any]:
        return {
            "scope": self.scope,
            "powLimitBits": self.pow_limit_bits,
            "powLimit": decode_compact(self.pow_limit_bits),
            "legacyAveragingWindow": 17,
            "legacyTargetSpacing": 75,
            "nu7AveragingWindow": 102,
            "nu7TargetSpacing": 25,
            "maxAdjustUp": 16,
            "maxAdjustDown": 32,
            "blossomActivation": self.blossom_activation,
            "nu7Activation": self.nu7_activation,
            "minimumEligibleParent": self.minimum_eligible_parent,
            "fixedDifficulty": self.fixed_difficulty,
        }


@dataclass(frozen=True)
class NegativeControl:
    """A named wrong target that the corresponding anchor must reject."""

    id: str
    vector_id: str
    incorrect_bits: int

PUBLIC_MAINNET = Selector("public", network="mainnet")
PUBLIC_TESTNET = Selector("public", network="testnet")
PUBLIC_REGTEST = Selector("public", network="regtest")
CONFIGURED_NU7_1000 = Selector("configuredTestnet", nu7_activation=1_000, pow_limit_bits=POW_LIMIT_BITS)
CONFIGURED_NU7_102 = Selector("configuredTestnet", nu7_activation=102, pow_limit_bits=POW_LIMIT_BITS)
CONFIGURED_TESTNET_MINIMUM = Selector(
    "configuredTestnet", nu7_activation=TESTNET_MINIMUM_DIFFICULTY_FIRST_CANDIDATE,
    pow_limit_bits=POW_LIMIT_BITS,
)

SELECTORS: Mapping[str, Selector] = {
    "public-mainnet": PUBLIC_MAINNET,
    "public-testnet": PUBLIC_TESTNET,
    "public-regtest": PUBLIC_REGTEST,
    "configured-nu7-1000": CONFIGURED_NU7_1000,
    "configured-nu7-102": CONFIGURED_NU7_102,
    "configured-testnet-minimum": CONFIGURED_TESTNET_MINIMUM,
}


# The historical timestamps are nonuniform, but this baseline remains strictly
# increasing. The activation fixture below substitutes its parent endpoint with
# a deliberately nonmonotonic, repeated sample.
def _nonuniform_history() -> tuple[Header, ...]:
    return tuple(
        Header(
            time=100_000 + index * 31 + (index * 17) % 29 - 14,
            bits=(0x03010000 if index < 11 else
                  0x03020000 if index < 85 else
                  0x03030000 if index % 3 else 0x03028000),
        )
        for index in range(113)
    )


# The endpoint groups have a unique upper median while the middle timestamps do
# not contribute to either endpoint. This makes the chosen two medians explicit.
def _endpoint_history(parent_median: int, older_median: int, bits: int) -> tuple[Header, ...]:
    headers = []
    for index in range(113):
        if index < 11:
            time = older_median + (index - 5) * 7
        elif index >= 102:
            time = parent_median + (index - 107) * 7
        else:
            time = 5_000 + index
        headers.append(Header(time=time, bits=bits))
    return tuple(headers)


def _with_parent_times(history: tuple[Header, ...], times: tuple[int, ...]) -> tuple[Header, ...]:
    """Replace only the chronological parent median sample."""
    if len(times) != 11:
        raise ValueError("the parent median sample must have eleven timestamps")
    return tuple(
        Header(time=times[index - (len(history) - 11)], bits=header.bits)
        if index >= len(history) - 11 else header
        for index, header in enumerate(history)
    )


def _retarget_history(parent_median: int, older_median: int,
                      target_bits: tuple[int, ...]) -> tuple[Header, ...]:
    """Make a 113-header ordinary retarget with an exact 102-target sample."""
    if len(target_bits) != 102:
        raise ValueError("ordinary NU7 retarget fixtures need 102 target samples")
    endpoint_times = _endpoint_history(parent_median, older_median, target_bits[0])
    return tuple(
        Header(time=header.time, bits=target_bits[index - 11] if index >= 11 else target_bits[0])
        for index, header in enumerate(endpoint_times)
    )


_NONUNIFORM = _nonuniform_history()
_WINDOW_ACTIVATION = _with_parent_times(_NONUNIFORM, (
    103_324, 103_190, 103_238, 103_257, 103_276, 103_171,
    103_343, 103_391, 103_410, 103_429, 103_324,
))
_NEGATIVE_DAMPING = _endpoint_history(5_000, 2_453, 0x03020000)
_LOWER_CLAMP = _endpoint_history(100, 10_100, 0x03020000)
_UPPER_CLAMP = _endpoint_history(15_100, 100, 0x03020000)
_DIVISION_ORDER = _endpoint_history(5_004, 2_450, 0x030186A0)
_GAP_HISTORY = _endpoint_history(6_000, 3_450, 0x03020000)
_EVEN_SHORTENED = (
    Header(time=1_000, bits=0x03020000),
    Header(time=2_000, bits=0x03020000),
    *(Header(time=2_000 + 10 * index, bits=0x03020000) for index in range(2, 93)),
    *(Header(time=3_500 + 10 * index, bits=0x03020000) for index in range(11)),
)
_MEAN_REMAINDER_CARRY = _retarget_history(
    5_000, 2_450, (0x0303E417,) * 101 + (0x0303E47D,))
_MEAN_UPWARD_ROUNDING = _retarget_history(
    5_000, 2_450, (0x0303E417,) * 101 + (0x0303E47C,))
_POW_LIMIT_CAP = _endpoint_history(15_100, 100, POW_LIMIT_BITS)
_MIXED_EXPONENT = _retarget_history(
    5_000, 2_450, (0x03020000,) * 101 + (0x02550000,))
_H102_HISTORY = tuple(Header(time=25 * index, bits=POW_LIMIT_BITS) for index in range(102))
_H103_HISTORY = tuple(Header(time=25 * index, bits=POW_LIMIT_BITS) for index in range(103))


VECTORS: tuple[Vector, ...] = (
    Vector("public-mainnet-no-minimum", PUBLIC_MAINNET, 1_000_000, 120_000, _NONUNIFORM,
           "Mainnet remains an ordinary retarget even for a large candidate-time gap."),
    Vector("public-testnet-ordinary", PUBLIC_TESTNET, 1_000_000, _NONUNIFORM[-1].time + 25, _NONUNIFORM,
           "Public Testnet is distinct from the configured accelerated Testnet parameters."),
    Vector("window-predecessor", CONFIGURED_NU7_1000, 999, 120_000, _NONUNIFORM,
           "Candidate before activation uses the 17-target, 75-second parameters."),
    Vector("window-activation", CONFIGURED_NU7_1000, 1_000, 120_000, _WINDOW_ACTIVATION,
           "Repeated, nonmonotonic parent times require sorting before the upper median."),
    Vector("window-successor", CONFIGURED_NU7_1000, 1_001, 120_000, _NONUNIFORM,
           "Successor keeps the activation-selected window and spacing."),
    Vector("even-shortened-older-median", CONFIGURED_NU7_102, 104, 3_601, _EVEN_SHORTENED,
           "The two-record older endpoint must select its upper median, not its lower value."),
    Vector("mean-remainder-carry", CONFIGURED_NU7_1000, 1_000, 6_000, _MEAN_REMAINDER_CARRY,
           "The target mean carries all 102 remainders before the consequential final quotient."),
    Vector("mean-upward-rounding", CONFIGURED_NU7_1000, 1_000, 6_000, _MEAN_UPWARD_ROUNDING,
           "The one-below mean must not round upward across the final quotient boundary."),
    Vector("pow-limit-final-cap", CONFIGURED_NU7_1000, 1_000, 6_000, _POW_LIMIT_CAP,
           "An ordinary retarget exceeding the PoW limit requires the final target cap."),
    Vector("mixed-exponent-target-mean", CONFIGURED_NU7_1000, 1_000, 6_000, _MIXED_EXPONENT,
           "Canonical exponent-three and exponent-two targets must decode before averaging."),
    Vector("negative-damping-truncates-toward-zero", CONFIGURED_NU7_1000, 1_000, 6_000, _NEGATIVE_DAMPING,
           "Actual span is 2547, so (-3) / 4 must truncate to zero rather than floor to -1."),
    Vector("lower-adjustment-clamp", CONFIGURED_NU7_1000, 1_000, 6_000, _LOWER_CLAMP,
           "The heavily negative variance clamps to the 84 percent lower bound."),
    Vector("upper-adjustment-clamp", CONFIGURED_NU7_1000, 1_000, 6_000, _UPPER_CLAMP,
           "The heavily positive variance clamps to the 132 percent upper bound."),
    Vector("division-order-crossover", CONFIGURED_NU7_1000, 1_000, 6_000, _DIVISION_ORDER,
           "The target uses floor(mean / span) * bounded, not floor(mean * bounded / span)."),
    Vector("testnet-gap-449", CONFIGURED_TESTNET_MINIMUM, 299_188, _GAP_HISTORY[-1].time + 449, _GAP_HISTORY,
           "The NU7 Testnet exception remains false below the strict 450-second boundary."),
    Vector("testnet-gap-450", CONFIGURED_TESTNET_MINIMUM, 299_188, _GAP_HISTORY[-1].time + 450, _GAP_HISTORY,
           "The strict Testnet comparison remains false at exactly 450 seconds."),
    Vector("testnet-gap-451", CONFIGURED_TESTNET_MINIMUM, 299_188, _GAP_HISTORY[-1].time + 451, _GAP_HISTORY,
           "The first eligible parent and a 451-second gap select the limit."),
    Vector("testnet-last-ineligible-parent", CONFIGURED_TESTNET_MINIMUM, 299_187,
           _GAP_HISTORY[-1].time + 451, _GAP_HISTORY,
           "The parent immediately before the configured start cannot use minimum difficulty."),
    Vector("public-regtest-fixed", PUBLIC_REGTEST, 1_000, 999_999, _NONUNIFORM,
           "Actual Regtest returns its fixed PoW limit before all Testnet and retarget logic."),
    # These are candidate heights, with all available ancestors from genesis.
    # Through H102 the source selects the limit; Zebra still applies damping
    # to its limit-valued mean. The next candidate has the older endpoint.
    Vector("short-window-h102-discrepancy", CONFIGURED_NU7_102, 102, 2_550, _H102_HISTORY,
           "Retained short-history disagreement: source limit versus pinned native 0x0303e946."),
    Vector("short-window-h103-agreement", CONFIGURED_NU7_102, 103, 2_575, _H103_HISTORY,
           "The following supplied context retargets to the shared 0x0303ebaa target."),
)


# These are intentionally literal observations. `verify_fixture()` independently
# recomputes `source_bits`; no expected value is obtained by calling the native
# executable or Zebra code.
EXPECTED_OBSERVATIONS: Mapping[str, ExpectedObservation] = {
    "public-mainnet-no-minimum": ExpectedObservation(0x03026840, 0x03026840),
    "public-testnet-ordinary": ExpectedObservation(0x03026840, 0x03026840),
    "window-predecessor": ExpectedObservation(0x03026840, 0x03026840),
    "window-activation": ExpectedObservation(0x03025965, 0x03025965),
    "window-successor": ExpectedObservation(0x03025965, 0x03025965),
    "even-shortened-older-median": ExpectedObservation(0x0301CA34, 0x0301CA34),
    "mean-remainder-carry": ExpectedObservation(0x0303E418, 0x0303E418),
    "mean-upward-rounding": ExpectedObservation(0x0303DA22, 0x0303DA22),
    "pow-limit-final-cap": ExpectedObservation(0x03040000, 0x03040000),
    "mixed-exponent-target-mean": ExpectedObservation(0x0301F20C, 0x0301F20C),
    "negative-damping-truncates-toward-zero": ExpectedObservation(0x0301FC02, 0x0301FC02),
    "lower-adjustment-clamp": ExpectedObservation(0x0301AABA, 0x0301AABA),
    "upper-adjustment-clamp": ExpectedObservation(0x03029E92, 0x03029E92),
    "division-order-crossover": ExpectedObservation(0x030184A1, 0x030184A1),
    "testnet-gap-449": ExpectedObservation(0x0301FC02, 0x0301FC02),
    "testnet-gap-450": ExpectedObservation(0x0301FC02, 0x0301FC02),
    "testnet-gap-451": ExpectedObservation(0x03040000, 0x03040000),
    "testnet-last-ineligible-parent": ExpectedObservation(0x0301D7C0, 0x0301D7C0),
    "public-regtest-fixed": ExpectedObservation(0x200F0F0F, 0x200F0F0F),
    "short-window-h102-discrepancy": ExpectedObservation(0x03040000, 0x0303E946),
    "short-window-h103-agreement": ExpectedObservation(0x0303EBAA, 0x0303EBAA),
}


NEGATIVE_CONTROLS: tuple[NegativeControl, ...] = (
    NegativeControl("floor-negative-damping", "negative-damping-truncates-toward-zero", 0x0301FBCF),
    NegativeControl("multiply-before-dividing", "division-order-crossover", 0x030186C7),
    NegativeControl("erase-h102-discrepancy", "short-window-h102-discrepancy", 0x03040000),
    NegativeControl("chronological-parent-median", "window-activation", 0x030250EF),
    NegativeControl("lower-even-older-median", "even-shortened-older-median", 0x0301FC02),
    NegativeControl("drop-mean-remainders", "mean-remainder-carry", 0x0303DA22),
    NegativeControl("round-mean-upward", "mean-upward-rounding", 0x0303E418),
    NegativeControl("omit-final-pow-limit-cap", "pow-limit-final-cap", 0x03053D24),
    NegativeControl("average-compact-before-decoding", "mixed-exponent-target-mean", 0x0245BA00),
)


def decode_compact(bits: int) -> int:
    """Decode a valid positive compact target using plain integer arithmetic."""
    if not 0 < bits <= 0xFFFF_FFFF or bits & 0x0080_0000:
        raise ValueError(f"invalid compact target {bits:#x}")
    exponent, mantissa = bits >> 24, bits & 0x007F_FFFF
    if mantissa == 0:
        raise ValueError(f"zero compact target {bits:#x}")
    if exponent <= 3:
        return mantissa >> (8 * (3 - exponent))
    return mantissa << (8 * (exponent - 3))


def encode_compact(target: int) -> int:
    """Encode a positive target by the protocol compact-target integer rule."""
    if target <= 0:
        raise ValueError("compact target must be positive")
    size = (target.bit_length() + 7) // 8
    mantissa = target << (8 * (3 - size)) if size <= 3 else target >> (8 * (size - 3))
    if mantissa & 0x0080_0000:
        mantissa >>= 8
        size += 1
    if size > 0xFF or not 0 < mantissa <= 0x007F_FFFF:
        raise ValueError("target is not compact-representable")
    return (size << 24) | mantissa


def trunc_div(numerator: int, denominator: int) -> int:
    """Signed division toward zero for a positive denominator."""
    if denominator <= 0:
        raise ValueError("damping denominator must be positive")
    return -((-numerator) // denominator) if numerator < 0 else numerator // denominator


def _parameters(selector: Selector) -> tuple[int, int, bool, bool]:
    """Return (pow limit, NU7 activation, Testnet exception, fixed target)."""
    if selector.kind == "public":
        if selector.network == "mainnet":
            return decode_compact(MAINNET_POW_LIMIT_BITS), 3_543_405, False, False
        if selector.network == "testnet":
            return decode_compact(TESTNET_POW_LIMIT_BITS), 4_465_026, True, False
        if selector.network == "regtest":
            return decode_compact(REGTEST_POW_LIMIT_BITS), 0, False, True
    if selector.kind == "configuredTestnet":
        assert selector.nu7_activation is not None and selector.pow_limit_bits is not None
        return decode_compact(selector.pow_limit_bits), selector.nu7_activation, True, False
    raise ValueError("profile selectors need their checked-in profile parameters, not fixture arithmetic")

def lean_consensus(selector: Selector) -> LeanConsensus:
    """Return explicit source-relation parameters for a fixture selector."""
    if selector.kind == "public":
        if selector.network == "mainnet":
            return LeanConsensus(
                "public-mainnet", MAINNET_POW_LIMIT_BITS, 653_600, 3_543_405, None, False)
        if selector.network == "testnet":
            return LeanConsensus(
                "public-testnet", TESTNET_POW_LIMIT_BITS, 584_000, 4_465_026,
                TESTNET_MINIMUM_DIFFICULTY_PARENT_HEIGHT, False)
        if selector.network == "regtest":
            return LeanConsensus(
                "public-regtest", REGTEST_POW_LIMIT_BITS, None, None, None, True)
    if selector.kind == "configuredTestnet":
        assert selector.nu7_activation is not None and selector.pow_limit_bits is not None
        return LeanConsensus(
            "configured-testnet", selector.pow_limit_bits, 1, selector.nu7_activation,
            TESTNET_MINIMUM_DIFFICULTY_PARENT_HEIGHT, False)
    raise ValueError("profile selectors need their checked-in profile parameters, not fixture arithmetic")


def _target_sample_summary(headers: Sequence[Header]) -> tuple[list[int], list[dict[str, int]]]:
    """Decode and compactly disclose every distinct target in a sample."""
    targets = [decode_compact(header.bits) for header in headers]
    counts: dict[int, int] = {}
    for header, target in zip(headers, targets, strict=True):
        if encode_compact(target) != header.bits:
            raise ValueError(f"noncanonical compact target {header.bits:#010x}")
        counts[header.bits] = counts.get(header.bits, 0) + 1
    return targets, [
        {"bits": bits, "target": decode_compact(bits), "count": count}
        for bits, count in counts.items()
    ]


def source_details(vector: Vector) -> dict[str, Any]:
    """Independently derive the protocol-level target selection and arithmetic."""
    limit, nu7_activation, is_testnet, fixed = _parameters(vector.selector)
    if fixed:
        return {"reason": "fixed-regtest", "target": limit}
    if not vector.history:
        return {"reason": "empty-history-limit", "target": limit}
    nu7 = vector.candidate_height >= nu7_activation
    window, spacing = (102, 25) if nu7 else (17, 75)
    parent = vector.candidate_height - 1
    delay = 450 if nu7 else spacing * 6
    if (is_testnet and parent >= TESTNET_MINIMUM_DIFFICULTY_PARENT_HEIGHT
            and vector.candidate_time > vector.history[-1].time + delay):
        return {"reason": "testnet-minimum", "target": limit}
    if len(vector.history) <= window:
        return {"reason": "short-history-limit", "target": limit}

    target_headers = vector.history[-window:]
    targets, target_samples = _target_sample_summary(target_headers)
    target_sum = sum(targets)
    mean = target_sum // window
    parent_chronological = [header.time for header in vector.history[-11:]]
    older_chronological = [header.time for header in vector.history[:-window][-11:]]
    parent_times = sorted(parent_chronological)
    older_times = sorted(older_chronological)
    parent_median = parent_times[len(parent_times) // 2]
    older_median = older_times[len(older_times) // 2]
    ideal = window * spacing
    actual = parent_median - older_median
    damping = trunc_div(actual - ideal, 4)
    lower = ideal * 84 // 100
    upper = ideal * 132 // 100
    bounded = max(lower, min(upper, ideal + damping))
    uncapped = (mean // ideal) * bounded
    target = min(limit, uncapped)
    return {
        "reason": "retarget",
        "window": window,
        "spacing": spacing,
        "targetSamples": target_samples,
        "targetSum": target_sum,
        "mean": mean,
        "meanRemainder": target_sum % window,
        "parentTimestampSample": parent_chronological,
        "parentSortedTimestampSample": parent_times,
        "parentMedian": parent_median,
        "olderTimestampSample": older_chronological,
        "olderSortedTimestampSample": older_times,
        "olderMedian": older_median,
        "idealSpan": ideal,
        "actualSpan": actual,
        "signedDamping": damping,
        "lowerBound": lower,
        "upperBound": upper,
        "boundedSpan": bounded,
        "powLimit": limit,
        "uncappedTarget": uncapped,
        "target": target,
    }


def _wrong_alternative_bits(control: NegativeControl, vector: Vector) -> int:
    """Independently apply one deliberately wrong final-target calculation."""
    if control.id == "erase-h102-discrepancy":
        return EXPECTED_OBSERVATIONS[vector.id].source_bits

    details = source_details(vector)
    if details["reason"] != "retarget":
        raise ValueError(f"{control.id}: wrong alternative needs an ordinary retarget")
    limit, _, _, _ = _parameters(vector.selector)
    window = int(details["window"])
    ideal = int(details["idealSpan"])
    targets = [decode_compact(header.bits) for header in vector.history[-window:]]
    parent_chronological = [header.time for header in vector.history[-11:]]
    older_chronological = [header.time for header in vector.history[:-window][-11:]]
    parent_median = sorted(parent_chronological)[len(parent_chronological) // 2]
    older_median = sorted(older_chronological)[len(older_chronological) // 2]

    def adjusted_bits(mean: int, parent: int, older: int, *, floor_negative: bool = False,
                      cap: bool = True) -> int:
        actual = parent - older
        damping = ((actual - ideal) // 4 if floor_negative else trunc_div(actual - ideal, 4))
        bounded = max(ideal * 84 // 100, min(ideal * 132 // 100, ideal + damping))
        target = (mean // ideal) * bounded
        return encode_compact(min(limit, target) if cap else target)

    mean = sum(targets) // window
    if control.id == "floor-negative-damping":
        return adjusted_bits(mean, parent_median, older_median, floor_negative=True)
    if control.id == "multiply-before-dividing":
        bounded = int(details["boundedSpan"])
        return encode_compact(min(limit, (mean * bounded) // ideal))
    if control.id == "chronological-parent-median":
        return adjusted_bits(mean, parent_chronological[len(parent_chronological) // 2], older_median)
    if control.id == "lower-even-older-median":
        older = sorted(older_chronological)
        return adjusted_bits(mean, parent_median, older[(len(older) - 1) // 2])
    if control.id == "drop-mean-remainders":
        return adjusted_bits(sum(target // window for target in targets), parent_median, older_median)
    if control.id == "round-mean-upward":
        return adjusted_bits((sum(targets) + window - 1) // window, parent_median, older_median)
    if control.id == "omit-final-pow-limit-cap":
        return adjusted_bits(mean, parent_median, older_median, cap=False)
    if control.id == "average-compact-before-decoding":
        compact_mean = sum(header.bits for header in vector.history[-window:]) // window
        return adjusted_bits(decode_compact(compact_mean), parent_median, older_median)
    raise ValueError(f"{control.id}: unknown wrong alternative")


def source_bits(vector: Vector) -> int:
    """The independently derived compact source target for a fixture vector."""
    return encode_compact(int(source_details(vector)["target"]))

def lean_vector(vector: Vector) -> dict[str, Any]:
    """Pure-relation input paired with one native observation vector."""
    expected = EXPECTED_OBSERVATIONS[vector.id]
    return {
        "id": vector.id,
        "consensus": lean_consensus(vector.selector).as_json(),
        "parentHeight": vector.candidate_height - 1,
        "candidateTime": vector.candidate_time,
        "ancestors": [header.as_json() for header in vector.history],
        "expectedSourceBits": expected.source_bits,
        "expectedNativeBits": expected.native_bits,
        "nativeAgreement": expected.source_bits == expected.native_bits,
        "sourceDetails": source_details(vector),
    }


def lean_vectors(vectors: Sequence[Vector] = VECTORS) -> tuple[dict[str, Any], ...]:
    """Deterministic paired inputs without importing an executable observer."""
    return tuple(lean_vector(vector) for vector in vectors)


def lean_fixture_payload(vectors: Sequence[Vector] = VECTORS) -> dict[str, Any]:
    return {"schemaVersion": SCHEMA_VERSION, "vectors": list(lean_vectors(vectors))}


def canonical_lean_fixture(vectors: Sequence[Vector] = VECTORS) -> bytes:
    return json.dumps(lean_fixture_payload(vectors), sort_keys=True, separators=(",", ":")).encode("utf-8")


def request_payload(vectors: Sequence[Vector] = VECTORS) -> dict[str, Any]:
    """Return the exact schema accepted by `--observe-difficulty`."""
    return {"schemaVersion": SCHEMA_VERSION, "vectors": [vector.as_json() for vector in vectors]}


def canonical_request(vectors: Sequence[Vector] = VECTORS) -> bytes:
    """Stable bytes for a hashable observer input; no path-dependent formatting."""
    return json.dumps(request_payload(vectors), sort_keys=True, separators=(",", ":")).encode("utf-8")


def request_sha256(vectors: Sequence[Vector] = VECTORS) -> str:
    return sha256(canonical_request(vectors)).hexdigest()


def fixture_inventory_payload(lean_fixture_hash: str, native_request_hash: str) -> dict[str, Any]:
    """Canonically describe the paired inputs and every required wrong result."""
    return {
        "leanFixtureSha256": lean_fixture_hash,
        "nativeRequestSha256": native_request_hash,
        "negativeControls": [
            {
                "id": control.id,
                "vectorId": control.vector_id,
                "incorrectBits": control.incorrect_bits,
            }
            for control in NEGATIVE_CONTROLS
        ],
    }


def fixture_inventory_sha256() -> str:
    """Bind fixture content and required alternate compact results in one digest."""
    payload = fixture_inventory_payload(sha256(canonical_lean_fixture()).hexdigest(), request_sha256())
    return sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def write_request(path: Path, vectors: Sequence[Vector] = VECTORS) -> str:
    """Write canonical input and return the request hash echoed by the native observer."""
    contents = canonical_request(vectors)
    path.write_bytes(contents)
    return sha256(contents).hexdigest()


def observer_command(program: Path, vector_file: Path) -> tuple[str, str, str]:
    """Command shape for an already-built historical-canopy-reference binary."""
    return str(program), "--observe-difficulty", str(vector_file)


NATIVE_IMPLEMENTATION = "pinned-zebra-state::service::check::difficulty::AdjustedDifficulty"


def _same_json_type_and_value(actual: Any, expected: Any) -> bool:
    """Compare decoded JSON without Python's bool/int or float/int equivalence."""
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return set(actual) == set(expected) and all(
            _same_json_type_and_value(actual[key], value) for key, value in expected.items())
    if isinstance(expected, list):
        return len(actual) == len(expected) and all(
            _same_json_type_and_value(value, expected[index]) for index, value in enumerate(actual))
    return actual == expected


def _expected_native_observation(vector: Vector) -> dict[str, Any]:
    """Derive every echoed native context field from the requested vector."""
    expected = EXPECTED_OBSERVATIONS[vector.id]
    selector = vector.selector.as_json()
    if vector.selector.kind == "public":
        assert vector.selector.network is not None
        network = vector.selector.network
        native_network = {"mainnet": "Mainnet", "testnet": "Testnet", "regtest": "Regtest"}[network]
        selector_type, network_semantics = f"public-{network}", network
    elif vector.selector.kind == "configuredTestnet":
        native_network, selector_type, network_semantics = (
            "UnknownTestnet", "configured-testnet", "testnet")
    else:
        raise ValueError(f"{vector.id}: native context cannot be derived for {vector.selector.kind!r}")
    return {
        "id": vector.id,
        "selector": selector,
        "selectorType": selector_type,
        "network": native_network,
        "networkSemantics": network_semantics,
        "candidateHeight": vector.candidate_height,
        "candidateTime": vector.candidate_time,
        "historyOrder": "chronological",
        "historyLength": len(vector.history),
        "bits": expected.native_bits,
        "bitsHex": f"0x{expected.native_bits:08x}",
    }


def validate_observations(report: Mapping[str, Any], vectors: Sequence[Vector] = VECTORS) -> None:
    """Check a native report's exact identity, context, types, and literal bits."""
    if type(report) is not dict:
        raise ValueError("difficulty observer report is not an object")
    required_top_level = {
        "schemaVersion": SCHEMA_VERSION,
        "outcome": "ok",
        "implementation": NATIVE_IMPLEMENTATION,
        "requestSha256": request_sha256(vectors),
    }
    if set(report) != {*required_top_level, "observations"}:
        raise ValueError("difficulty observer has missing or unexpected top-level fields")
    for key, expected in required_top_level.items():
        if not _same_json_type_and_value(report[key], expected):
            raise ValueError(f"difficulty observer has an invalid {key}")
    observations = report["observations"]
    if type(observations) is not list:
        raise ValueError("difficulty observer observations are not a list")
    if len(observations) != len(vectors) or any(type(item) is not dict for item in observations):
        raise ValueError("difficulty observer reordered, omitted, duplicated, or malformed observations")
    observed_ids = [item.get("id") for item in observations]
    expected_ids = [vector.id for vector in vectors]
    if observed_ids != expected_ids:
        raise ValueError("difficulty observer reordered, omitted, duplicated, or unknown vector IDs")
    for vector, observation in zip(vectors, observations, strict=True):
        expected = _expected_native_observation(vector)
        if not _same_json_type_and_value(observation, expected):
            raise ValueError(f"{vector.id}: native context, type, or bits rendering differs from the request")


def invoke(program: Path, vectors: Sequence[Vector] = VECTORS, *, cwd: Path | None = None,
           timeout: int = 120) -> dict[str, Any]:
    """Run the built observer through its ordinary file-based integration interface."""
    with tempfile.TemporaryDirectory(prefix="historical-difficulty-") as temporary:
        vector_file = Path(temporary) / "vectors.json"
        write_request(vector_file, vectors)
        completed = subprocess.run(
            observer_command(program, vector_file), cwd=cwd, check=True, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout,
        )
    report = json.loads(completed.stdout)
    validate_observations(report, vectors)
    return report


def verify_fixture(vectors: Iterable[Vector] = VECTORS) -> None:
    """Fail if a literal anchor stops following the independent arithmetic derivation."""
    vectors = tuple(vectors)
    ids = tuple(vector.id for vector in vectors)
    if len(ids) != len(set(ids)) or set(ids) != set(EXPECTED_OBSERVATIONS):
        raise ValueError("fixture IDs and expected observations must be a one-to-one set")
    for vector in vectors:
        expected = EXPECTED_OBSERVATIONS[vector.id]
        if source_bits(vector) != expected.source_bits:
            raise ValueError(f"{vector.id}: literal source target is not independently derived")
    by_id = {vector.id: vector for vector in vectors}
    control_ids = tuple(control.id for control in NEGATIVE_CONTROLS)
    if len(control_ids) != len(set(control_ids)):
        raise ValueError("duplicate wrong-alternative control")
    for control in NEGATIVE_CONTROLS:
        if control.vector_id not in by_id:
            raise ValueError(f"{control.id}: control anchor is absent")
        expected = EXPECTED_OBSERVATIONS[control.vector_id]
        if control.incorrect_bits == expected.native_bits:
            raise ValueError(f"{control.id}: negative control does not distinguish its anchor")
        if _wrong_alternative_bits(control, by_id[control.vector_id]) != control.incorrect_bits:
            raise ValueError(f"{control.id}: wrong alternative literal is not independently derived")
    h102 = EXPECTED_OBSERVATIONS["short-window-h102-discrepancy"]
    h103 = EXPECTED_OBSERVATIONS["short-window-h103-agreement"]
    if h102.source_bits == h102.native_bits or h103.source_bits != h103.native_bits:
        raise ValueError("short-window discrepancy scope changed")


verify_fixture()
