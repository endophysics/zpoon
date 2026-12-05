"""Bind ZIP 244 worker transcripts and comparison completions to one qualified plan."""
from __future__ import annotations

from dataclasses import asdict, dataclass, replace
import hashlib
import json
from typing import Any, Iterable

from qualification import require

Json = dict[str, Any]


@dataclass(frozen=True)
class Binding:
    case: str
    operation: str
    provider: str
    requestSha256: str


def binding(request: Json, provider: str) -> Binding:
    identifier, operation = request.get("id"), request.get("operation")
    require(isinstance(identifier, str) and operation in ("txid", "authorization", "signature"),
            f"{provider}: response or request lacks a digest case identity")
    encoded = json.dumps(request, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    return Binding(identifier, operation, provider, hashlib.sha256(encoded).hexdigest())


class Lane:
    """Reconcile a provider's wire batch and retain only the work it reached."""

    def __init__(self, label: str, provider: str, required: Iterable[str], applicable: Iterable[Json]):
        self.label = label
        self.provider = provider
        self.applicable = tuple(binding(request, provider) for request in applicable)
        self._by_id = {entry.case: entry for entry in self.applicable}
        require(len(self._by_id) == len(self.applicable), f"{label}: duplicate applicable case identities")
        required_ids = set(required)
        require(required_ids <= self._by_id.keys(),
                f"{label}: applicability omitted required cells {sorted(required_ids - self._by_id.keys())}")
        self.required = tuple(self._by_id[identifier] for identifier in sorted(required_ids))
        self.attempted: tuple[Binding, ...] = ()
        self.dispatched: tuple[Binding, ...] = ()
        self.raw_output: Json | None = None
        self.associated: list[Binding] = []
        self._return_started = False
        self._return_complete = False
        self.compared: dict[str, Binding] = {}

    def check_dispatch(self, requests: Iterable[Json]) -> None:
        require(not self.attempted, f"{self.label}: dispatch already attempted")
        found = tuple(binding(request, self.provider) for request in requests)
        if found != self.applicable:
            actual = {entry.case: entry for entry in found}
            missing = sorted(self._by_id.keys() - actual.keys())
            unexpected = sorted(actual.keys() - self._by_id.keys())
            substituted = sorted(key for key in actual.keys() & self._by_id.keys() if actual[key] != self._by_id[key])
            raise ValueError(f"{self.label}: dispatch differs from applicable plan: "
                             f"missing={missing}, unexpected={unexpected}, substituted={substituted}; "
                             "order and multiplicity must also agree")
        self.attempted = found

    def record_execution(self, stdout: Json, lines: int) -> None:
        require(self.attempted and self.raw_output is None, f"{self.label}: execution outside one checked attempt")
        self.dispatched = self.attempted
        self.raw_output = {"stdout": stdout, "lines": lines}

    def record_return(self, responses: Iterable[Json]) -> list[Json]:
        require(self.dispatched and not self._return_started, f"{self.label}: response outside one checked dispatch")
        self._return_started = True
        observations = []
        for index, response in enumerate(responses):
            require(isinstance(response, dict) and response.get("provider") == self.provider and
                    isinstance(response.get("request"), dict),
                    f"{self.label}: response {index} provider or request association differs")
            entry = binding(response["request"], self.provider)
            expected = self.dispatched[index] if index < len(self.dispatched) else None
            require(entry == expected, f"{self.label}: returned observations differ from applicable plan at {index}: "
                    f"expected {expected}, found {entry}")
            self.associated.append(entry)
            observations.append(response)
        missing = [entry.case for entry in self.dispatched[len(self.associated):]]
        require(not missing, f"{self.label}: returned observations differ from applicable plan: missing={missing}")
        self._return_complete = True
        return observations

    def record_comparison(self, result: Binding | None) -> None:
        require(self._return_complete, f"{self.label}: comparison before a complete checked return")
        require(isinstance(result, Binding), f"{self.label}: comparator produced no comparison binding")
        require(self._by_id.get(result.case) == result and result.case not in self.compared,
                f"{self.label}: duplicate or foreign completed comparison {result.case}")
        self.compared[result.case] = result

    def _records(self) -> Json:
        return {stage: [asdict(entry) for entry in rows] for stage, rows in (
            ("required", self.required), ("applicable", self.applicable), ("dispatched", self.dispatched),
            ("returned", self.associated), ("independentlyCompared", self.compared.values()),
        )}

    def progress(self) -> Json:
        records = {**self._records(), "attempted": [asdict(entry) for entry in self.attempted]}
        counts = {key: len(rows) for key, rows in records.items()}
        counts["rawOutput"] = self.raw_output["lines"] if self.raw_output is not None else 0
        if self.compared:
            stage = "compared" if len(self.compared) == len(self.applicable) else "partially-compared"
        elif self._return_complete:
            stage = "associated"
        elif self.associated:
            stage = "partially-associated"
        elif self.dispatched:
            stage = "dispatched"
        elif self.attempted:
            stage = "attempted"
        else:
            stage = "applicable"
        return {"lastEstablished": stage, "counts": counts, "bindings": records, "rawOutput": self.raw_output}

    def finish(self) -> Json:
        require(self._return_complete, f"{self.label}: applicable observations were not dispatched and returned")
        missing = self._by_id.keys() - self.compared.keys()
        require(not missing, f"{self.label}: omitted completed comparisons {sorted(missing)}")
        return self._records()


def reconcile_plan(generated: tuple[Binding, ...], lean_lanes: Iterable[Lane], native_lane: Lane,
                   applicability: dict[str, bool], *, label: str = "ZIP244") -> None:
    """Keep the original job, ordinal, context, and source hash in every lane."""
    by_id = {entry.case: entry for entry in generated}
    require(len(by_id) == len(generated), f"{label} generated identities are not unique across source lanes")
    require(by_id.keys() == applicability.keys(), f"{label} native eligibility does not cover all generated identities")
    lean = [entry for lane in lean_lanes for entry in lane.applicable]
    require(len(lean) == len(generated) and {entry.case: entry for entry in lean} == by_id,
            f"{label} generated-to-Lean request bindings differ")
    expected_native = {key: replace(by_id[key], provider=native_lane.provider)
                       for key, eligible in applicability.items() if eligible}
    require({entry.case: entry for entry in native_lane.applicable} == expected_native,
            f"{label} generated-to-native request bindings or eligibility differ")


class ObservationProgress:
    """Live stage state owned by the existing qualification receipt."""

    def __init__(self) -> None:
        self.phase = "generation"
        self.last_established: str | None = None
        self.active_lane: Lane | None = None
        self.generated: tuple[Binding, ...] = ()
        self.lanes: dict[str, Lane] = {}

    def snapshot(self) -> Json:
        lanes = {label: lane.progress() for label, lane in self.lanes.items()}
        last = self.last_established
        if self.active_lane is not None:
            label = self.active_lane.label
            last = f"{label}:{lanes[label]['lastEstablished']}"
        return {"phase": self.phase, "lastEstablished": last,
                "generatedCount": len(self.generated), "generated": [asdict(entry) for entry in self.generated],
                "lanes": lanes}
