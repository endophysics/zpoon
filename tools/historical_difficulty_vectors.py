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


# Nonuniform values ensure that the 17 and 102 target samples have different
# means. Timestamps are intentionally not monotonic inside a median sample.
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


_NONUNIFORM = _nonuniform_history()
_NEGATIVE_DAMPING = _endpoint_history(5_000, 2_453, 0x03020000)
_LOWER_CLAMP = _endpoint_history(100, 10_100, 0x03020000)
_UPPER_CLAMP = _endpoint_history(15_100, 100, 0x03020000)
_DIVISION_ORDER = _endpoint_history(5_004, 2_450, 0x030186A0)
_GAP_HISTORY = _endpoint_history(6_000, 3_450, 0x03020000)
_H102_HISTORY = tuple(Header(time=25 * index, bits=POW_LIMIT_BITS) for index in range(102))
_H103_HISTORY = tuple(Header(time=25 * index, bits=POW_LIMIT_BITS) for index in range(103))


VECTORS: tuple[Vector, ...] = (
    Vector("public-mainnet-no-minimum", PUBLIC_MAINNET, 1_000_000, 120_000, _NONUNIFORM,
           "Mainnet remains an ordinary retarget even for a large candidate-time gap."),
    Vector("public-testnet-ordinary", PUBLIC_TESTNET, 1_000_000, _NONUNIFORM[-1].time + 25, _NONUNIFORM,
           "Public Testnet is distinct from the configured accelerated Testnet parameters."),
    Vector("window-predecessor", CONFIGURED_NU7_1000, 999, 120_000, _NONUNIFORM,
           "Candidate before activation uses the 17-target, 75-second parameters."),
    Vector("window-activation", CONFIGURED_NU7_1000, 1_000, 120_000, _NONUNIFORM,
           "Activation selects the 102-target, 25-second parameters at the candidate height."),
    Vector("window-successor", CONFIGURED_NU7_1000, 1_001, 120_000, _NONUNIFORM,
           "Successor keeps the activation-selected window and spacing."),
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


def source_details(vector: Vector) -> dict[str, int | str]:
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

    targets = [decode_compact(header.bits) for header in vector.history[-window:]]
    mean = sum(targets) // window
    parent_times = sorted(header.time for header in vector.history[-11:])
    older_times = sorted(header.time for header in vector.history[:-window][-11:])
    parent_median = parent_times[len(parent_times) // 2]
    older_median = older_times[len(older_times) // 2]
    ideal = window * spacing
    actual = parent_median - older_median
    damping = trunc_div(actual - ideal, 4)
    lower = ideal * 84 // 100
    upper = ideal * 132 // 100
    bounded = max(lower, min(upper, ideal + damping))
    target = min(limit, (mean // ideal) * bounded)
    return {
        "reason": "retarget",
        "window": window,
        "spacing": spacing,
        "mean": mean,
        "parentMedian": parent_median,
        "olderMedian": older_median,
        "actual": actual,
        "damping": damping,
        "bounded": bounded,
        "target": target,
    }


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


def write_request(path: Path, vectors: Sequence[Vector] = VECTORS) -> str:
    """Write canonical input and return the request hash echoed by the native observer."""
    path.write_bytes(canonical_request(vectors))
    return request_sha256(vectors)


def observer_command(program: Path, vector_file: Path) -> tuple[str, str, str]:
    """Command shape for an already-built historical-canopy-reference binary."""
    return str(program), "--observe-difficulty", str(vector_file)


def validate_observations(report: Mapping[str, Any], vectors: Sequence[Vector] = VECTORS) -> None:
    """Check an observer report against literal, independently-derived anchors."""
    if report.get("schemaVersion") != SCHEMA_VERSION or report.get("outcome") != "ok":
        raise ValueError("difficulty observer did not return the expected schema/outcome")
    if report.get("requestSha256") != request_sha256(vectors):
        raise ValueError("difficulty observer reported a different request hash")
    observations = report.get("observations")
    if not isinstance(observations, list):
        raise ValueError("difficulty observer omitted observations")
    expected_ids = [vector.id for vector in vectors]
    observed_ids = [item.get("id") for item in observations if isinstance(item, dict)]
    if observed_ids != expected_ids:
        raise ValueError("difficulty observer reordered, omitted, or duplicated vector IDs")
    for item in observations:
        assert isinstance(item, dict)
        expected = EXPECTED_OBSERVATIONS[item["id"]]
        if item.get("bits") != expected.native_bits:
            raise ValueError(f"{item['id']}: expected native bits {expected.native_bits:#010x}")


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
    for control in NEGATIVE_CONTROLS:
        expected = EXPECTED_OBSERVATIONS[control.vector_id]
        if control.vector_id not in by_id or control.incorrect_bits == expected.native_bits:
            raise ValueError(f"{control.id}: negative control does not distinguish its anchor")
    h102 = EXPECTED_OBSERVATIONS["short-window-h102-discrepancy"]
    h103 = EXPECTED_OBSERVATIONS["short-window-h103-agreement"]
    if h102.source_bits == h102.native_bits or h103.source_bits != h103.native_bits:
        raise ValueError("short-window discrepancy scope changed")


verify_fixture()
