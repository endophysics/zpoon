"""Bind ZIP 244 worker transcripts and comparison completions to one qualified plan."""
from __future__ import annotations

from dataclasses import asdict, dataclass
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
    """The request plan is fixed before a batch is filtered, written, or run."""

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
        self.dispatched: tuple[Binding, ...] | None = None
        self.returned: tuple[Binding, ...] | None = None
        self.compared: dict[str, Binding] = {}

    def _same_batch(self, stage: str, found: tuple[Binding, ...]) -> None:
        if found == self.applicable:
            return
        actual = {entry.case: entry for entry in found}
        missing = sorted(self._by_id.keys() - actual.keys())
        unexpected = sorted(actual.keys() - self._by_id.keys())
        substituted = sorted(key for key in actual.keys() & self._by_id.keys() if actual[key] != self._by_id[key])
        if not (missing or unexpected or substituted):
            detail = "duplicate or reordered case identities"
        else:
            detail = f"missing={missing}, unexpected={unexpected}, substituted={substituted}"
        raise ValueError(f"{self.label}: {stage} differs from applicable plan: {detail}")

    def record_dispatch(self, requests: Iterable[Json]) -> None:
        require(self.dispatched is None, f"{self.label}: dispatch already recorded")
        found = tuple(binding(request, self.provider) for request in requests)
        self._same_batch("dispatch", found)
        self.dispatched = found

    def record_return(self, responses: Iterable[Json]) -> None:
        require(self.dispatched is not None and self.returned is None,
                f"{self.label}: response outside one checked dispatch")
        found = []
        for response in responses:
            require(response.get("provider") == self.provider and isinstance(response.get("request"), dict),
                    f"{self.label}: response provider or request association differs")
            found.append(binding(response["request"], self.provider))
        returned = tuple(found)
        self._same_batch("returned observations", returned)
        self.returned = returned

    def record_comparison(self, result: Binding | None) -> None:
        require(self.returned is not None, f"{self.label}: comparison before a checked return")
        require(isinstance(result, Binding), f"{self.label}: comparator produced no comparison binding")
        require(self._by_id.get(result.case) == result and result.case not in self.compared,
                f"{self.label}: duplicate or foreign completed comparison {result.case}")
        self.compared[result.case] = result

    def finish(self) -> Json:
        require(self.dispatched is not None and self.returned is not None,
                f"{self.label}: applicable observations were not dispatched and returned")
        missing = self._by_id.keys() - self.compared.keys()
        require(not missing, f"{self.label}: omitted completed comparisons {sorted(missing)}")
        return {stage: [asdict(entry) for entry in rows] for stage, rows in (
            ("required", self.required), ("applicable", self.applicable), ("dispatched", self.dispatched),
            ("returned", self.returned), ("independentlyCompared", self.compared.values()),
        )}
