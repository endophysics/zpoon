"""Finite, independent inverse journal for full historical-state observations.

This is not a validator. Forward checkpoints must be supplied by a separate
original-byte checked replay, cross-checked against the native observer where
available. In particular, never feed an actor's detach result back as an
expected checkpoint. ``check`` exercises *supplied* states only; it is not a
genuine checked-history or cryptographic test.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from hashlib import sha256
import json
from typing import Any

MAPS = ("utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors",
        "saplingNullifiers", "orchardAnchors", "orchardNullifiers",
        "ironwoodAnchors", "ironwoodNullifiers", "prefix")
FIELDS = {"snapshot", "modern", "saplingActive", "nsmRaw", "profile", "maps", "headerWork"}


def _json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


def _pairs(rows: Any, name: str) -> list:
    if not isinstance(rows, list):
        raise ValueError(f"{name}: expected entry array")
    seen = set()
    result = []
    for row in rows:
        if not isinstance(row, list) or len(row) != 2:
            raise ValueError(f"{name}: expected [key,value]")
        key = row[0]
        if name == "utxos":
            if not (isinstance(key, list) and len(key) == 2 and isinstance(key[0], str)
                    and type(key[1]) is int and key[1] >= 0):
                raise ValueError(f"{name}: malformed outpoint")
        elif name == "prefix":
            if type(key) is not int or key < 0:
                raise ValueError(f"{name}: malformed height")
        elif not isinstance(key, str):
            raise ValueError(f"{name}: malformed hash key")
        encoded = _json(key)
        if encoded in seen:
            raise ValueError(f"{name}: duplicate key")
        seen.add(encoded)
        result.append(deepcopy(row))
    result.sort(key=lambda row: _json(row[0]))
    return result


def normalized(state: dict) -> dict:
    """Return a detached canonical full observation; map ordering is immaterial.

    All snapshot frames, history peak bytes, profiles, dormant-pool observations,
    and exact map *values* are retained. Nothing is reduced to a root or count.
    Duplicate map keys are refused, not silently collapsed.
    """
    if not isinstance(state, dict) or set(state) != FIELDS:
        raise ValueError("full state must contain every observation field")
    if not isinstance(state["headerWork"], list) or not all(type(w) is int and w >= 0 for w in state["headerWork"]):
        raise ValueError("invalid retained header work")
    maps = state["maps"]
    if not isinstance(maps, dict) or set(maps) != set(MAPS):
        raise ValueError("full state must contain every map")
    if not isinstance(state["profile"], dict):
        raise ValueError("full state profile must be an object")
    if type(state["saplingActive"]) is not bool or type(state["nsmRaw"]) is not int:
        raise ValueError("malformed Sapling flag or stored reserve")
    result = deepcopy(state)
    result["maps"] = {name: _pairs(maps[name], name) for name in MAPS}
    # Reject non-JSON values and non-finite floats even in otherwise opaque fields.
    _json(result)
    return result


def _digest(value: Any) -> str:
    return sha256(_json(value).encode("ascii")).hexdigest()


@dataclass(frozen=True)
class _Edit:
    path: tuple[str, ...]
    before_present: bool
    before: Any
    after_present: bool
    after: Any
    # For map entries, the path ends at the map, and key is its JSON encoding.
    key: str | None = None


def _edits(before: Any, after: Any, path: tuple[str, ...] = ()) -> list[_Edit]:
    if _json(before) == _json(after):
        return []
    if len(path) == 2 and path[0] == "maps":
        old = {_json(k): v for k, v in before}
        new = {_json(k): v for k, v in after}
        return [_Edit(path, k in old, deepcopy(old.get(k)), k in new, deepcopy(new.get(k)), k)
                for k in sorted(old.keys() | new.keys())
                if k not in old or k not in new or _json(old[k]) != _json(new[k])]
    if isinstance(before, dict) and isinstance(after, dict):
        edits = []
        for k in sorted(before.keys() | after.keys()):
            if k not in before or k not in after:
                edits.append(_Edit(path + (k,), k in before, deepcopy(before.get(k)),
                                   k in after, deepcopy(after.get(k))))
            else:
                edits.extend(_edits(before[k], after[k], path + (k,)))
        return edits
    return [_Edit(path, True, deepcopy(before), True, deepcopy(after))]


def _inverse(child: dict, record: "_Record") -> dict:
    if _json(child) != record.child:
        raise Refusal("wrong child")
    state = deepcopy(child)
    for edit in reversed(record.edits):
        parent = state
        for key in edit.path[:-1]:
            parent = parent[key]
        name = edit.path[-1]
        if edit.key is not None:
            entries = {_json(k): (k, v) for k, v in parent[name]}
            if (edit.key in entries) != edit.after_present or (edit.after_present and _json(entries[edit.key][1]) != _json(edit.after)):
                raise Refusal("journal child entry mismatch")
            if edit.before_present:
                entries[edit.key] = (json.loads(edit.key), deepcopy(edit.before))
            else:
                entries.pop(edit.key)
            parent[name] = [[k, v] for _, (k, v) in sorted(entries.items())]
        else:
            if (name in parent) != edit.after_present or (edit.after_present and _json(parent[name]) != _json(edit.after)):
                raise Refusal("journal child field mismatch")
            if edit.before_present:
                parent[name] = deepcopy(edit.before)
            else:
                del parent[name]
    if _digest(state) != record.parent_digest:
        raise Refusal("journal parent mismatch")
    return state


@dataclass(frozen=True)
class _Record:
    issued: int
    parent_digest: str
    child: str
    edits: tuple[_Edit, ...]


class Refusal(ValueError):
    """A reference association or stale-context refusal, not consensus invalidity."""


class Stale(Refusal):
    pass


class Reference:
    """Reference publication model, using independently supplied forward cuts.

    Records contain per-map-key old/new values (including absence) and exact
    before-images for all other changed JSON components. Detach actually applies
    inverse edits; it never obtains the parent from the actor or a saved state.
    Generation is operational, not part of the consensus observation.
    """
    def __init__(self, initial: dict):
        self._state = normalized(initial)
        self._records: list[_Record] = []
        self.generation = 0

    @property
    def state(self) -> dict:
        return deepcopy(self._state)

    @property
    def head(self) -> int | None:
        return self._records[-1].issued if self._records else None

    @staticmethod
    def _forward(parent: dict, expected: dict, issued: int) -> tuple[dict, _Record]:
        child = normalized(expected)
        if _json(child["profile"]) != _json(parent["profile"]):
            raise Refusal("forward profile mismatch")
        # Forward validity is deliberately delegated to the independent checked
        # replay; this model is not a second block validator.
        record = _Record(issued, _digest(parent), _json(child), tuple(_edits(parent, child)))
        return child, record

    @staticmethod
    def _detach(state: dict, records: list[_Record], undo: list[int]) -> tuple[dict, list[_Record]]:
        if not isinstance(undo, list) or any(type(i) is not int or i < 0 for i in undo):
            raise Refusal("malformed record list")
        remaining = list(records)
        for issued in undo:
            if not remaining or remaining[-1].issued != issued:
                raise Refusal("foreign, unavailable, reordered or duplicate record")
            state = _inverse(state, remaining.pop())
        return state, remaining

    def advance(self, expected: dict) -> int:
        issued = self.generation + 1
        try:
            state, record = self._forward(self._state, expected, issued)
        except (ValueError, TypeError):
            self.generation += 1
            raise
        self._state = state
        self._records.append(record)
        self.generation = issued
        return issued

    def detach(self, undo: list[int]) -> None:
        try:
            state, records = self._detach(self._state, self._records, undo)
        except (ValueError, TypeError, KeyError):
            self.generation += 1
            raise
        self._state, self._records = state, records
        self.generation += 1

    def switch(self, undo: list[int], expected_states: list[dict]) -> list[int]:
        # Charge a scope at each attempted check, not at publication. The
        # operational counter is outside the private journal being unwound.
        ids = []
        try:
            state, records = self._detach(self._state, self._records, undo)
            if not isinstance(expected_states, list):
                raise Refusal("expected a list of independent forward cuts")
        except (ValueError, TypeError, KeyError):
            self.fail()
            raise
        for expected in expected_states:
            self.generation += 1
            state, record = self._forward(state, expected, self.generation)
            records.append(record)
            ids.append(record.issued)
        if not ids:
            self.generation += 1
        self._state, self._records = state, records
        return ids

    def fail(self, accepted_prefix: int = 0) -> None:
        """Retire every attempted check, or the failed selection itself."""
        self.generation += accepted_prefix + 1

    def prepare(self) -> int:
        return self.generation

    def resume(self, token: int, expected: dict) -> int:
        if type(token) is not int or token != self.generation:
            self.generation += 1
            raise Stale("preparation generation is stale")
        return self.advance(expected)

    def compare(self, actor_state: dict) -> None:
        actual = normalized(actor_state)
        if _json(actual) != _json(self._state):
            raise AssertionError("complete branch observation differs from independent checkpoint")


def check() -> dict:
    """Run small deterministic supplied-state controls (not genuine evidence)."""
    from branch_reference_cases import check as supplied_check
    return supplied_check()
