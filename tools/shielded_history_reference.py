"""Finite source-byte shielded history model, not a consensus validator.

Uses the independent v6_reference block reader and v5_cases V5 reader, not
candidate projections or authorization jobs. The caller supplies a validated
profile and an explicitly identified independent root interpretation. This
model neither implements a note tree nor establishes proof or block acceptance.
Blocks are the complete positive-height sequence after genesis, not an MMR
window. Synthetic roots provide only abstract sequencing evidence.
"""
from __future__ import annotations

from dataclasses import dataclass
from types import MappingProxyType
from typing import Callable, Mapping, Sequence

import v6_reference
from v5_cases import parse_v5

POOLS = ("orchard", "ironwood")
Span = tuple[int, int]
Root = Callable[[str, tuple[bytes, ...]], bytes]


@dataclass(frozen=True)
class Event:
    pool: str
    block_index: int
    height: int
    transaction: int
    action: int
    position: int
    nullifier: bytes
    cmx: bytes
    transaction_span: Span
    bundle_span: Span
    action_span: Span
    nullifier_span: Span
    cmx_span: Span


@dataclass(frozen=True)
class Registration:
    height: int  # zero identifies the genesis initial root
    root: bytes
    commitments: tuple[bytes, ...]


@dataclass(frozen=True)
class PoolState:
    active: bool
    events: tuple[Event, ...]
    nullifiers: Mapping[bytes, bytes]
    commitments: tuple[bytes, ...]
    root: bytes
    anchors: Mapping[bytes, bytes]
    registrations: tuple[Registration, ...]


@dataclass(frozen=True)
class Cut:
    height: int
    pools: Mapping[str, PoolState]


def compare_inventory(expected: PoolState, *, nullifiers: Sequence[tuple[bytes, bytes]],
                      commitments: Sequence[bytes], anchors: Sequence[tuple[bytes, bytes]]) -> None:
    """Compare complete readback at one independently identified owning cut.

    The enclosing capture must bind the pool, generation and all pages to
    that cut. The index comparison refuses duplicate records, not just
    missing, extra or wrong-valued keys.
    """
    for label, rows, wanted in (("nullifiers", nullifiers, expected.nullifiers),
                                ("anchors", anchors, expected.anchors)):
        indexed = dict(rows)
        if len(indexed) != len(rows) or indexed != wanted:
            raise ValueError(f"{label} differ from source inventory")
    if len(commitments) != len(expected.commitments) or any(
        actual != wanted for actual, wanted in zip(commitments, expected.commitments, strict=True)
    ):
        raise ValueError("commitments differ from source order")


class Refusal(ValueError):
    """Model refusal, not an assertion of a native consensus rejection."""
    def __init__(self, reason: str, height: int, pool: str, transaction: int, action: int | None = None):
        self.reason, self.height, self.pool, self.transaction, self.action = reason, height, pool, transaction, action
        super().__init__(f"{reason}: height {height}, {pool}, transaction {transaction}, action {action}")


def _frozen(mapping: dict) -> Mapping:
    return MappingProxyType(mapping)


def _span(field: dict) -> Span:
    return tuple(field["location"])


class History:
    """Immutable-cut history with atomic candidate extension.

    ``profile`` is the caller's validated profile; policy uses its activations
    at the derived candidate height (parent height + 1). ``initial_roots`` are
    the prescribed genesis roots and must agree with the independent root on
    each empty commitment sequence. The callback must be deterministic and
    must not read candidate state or observed roots. No collision or root-origin
    uniqueness is assumed. The object stores original bytes for source readback.
    Other admission rules and actual block linkage are caller obligations.
    """
    def __init__(self, profile: dict, *, root_name: str, root: Root, initial_roots: Mapping[str, bytes]):
        if not root_name:
            raise ValueError("root interpretation must be identified")
        self.root_name, self._root = root_name, root
        activations = profile["consensus"]["activations"]
        self._activation = {"orchard": activations["nu5"], "ironwood": activations["nu6_3"]}
        states = {}
        for pool in POOLS:
            initial = initial_roots[pool]
            if root(pool, ()) != initial:
                raise ValueError(f"initial root disagreement: {pool}")
            states[pool] = PoolState(False, (), _frozen({}), (), initial,
                                     _frozen({initial: initial}), (Registration(0, initial, ()),))
        self._cuts = [Cut(0, _frozen(states))]
        self._blocks: list[bytes] = []

    @property
    def cuts(self) -> tuple[Cut, ...]:
        return tuple(self._cuts)

    @property
    def blocks(self) -> tuple[bytes, ...]:
        return tuple(self._blocks)

    @property
    def tip(self) -> Cut:
        return self._cuts[-1]

    def append(self, raw: bytes) -> Cut:
        """Read and check the whole candidate before atomically installing it."""
        height = self.tip.height + 1
        block, _ = v6_reference._block(raw, 0, len(raw))
        parent = self.tip.pools
        additions: dict[str, list[Event]] = {pool: [] for pool in POOLS}
        seen: dict[str, set[bytes]] = {pool: set() for pool in POOLS}
        # All bundle anchors are checked against the unchanged parent, never
        # against roots formed by earlier candidate transactions.
        for record in block["transactions"]:
            kind = record["classification"]
            if kind not in ("v5", "v6"):
                continue
            start, stop = record["location"]
            view = parse_v5(raw, start, stop) if kind == "v5" else record["v6"]
            for pool in (("orchard",) if kind == "v5" else POOLS):
                component = view[pool]
                rows = component["actions"]
                if not rows:
                    continue
                index = record["index"]
                activation = self._activation[pool]
                if activation is None or height < activation:
                    raise Refusal("inactive pool", height, pool, index)
                anchor = bytes.fromhex(component["anchor"]["wireHex"])
                if anchor not in parent[pool].anchors:
                    raise Refusal("unknown parent anchor", height, pool, index)
                bundle_span = (component["actionCount"]["location"][0], component["bindingSig"]["location"][1])
                for ordinal, row in enumerate(rows):
                    nf = bytes.fromhex(row["nullifier"]["wireHex"])
                    if nf in parent[pool].nullifiers or nf in seen[pool]:
                        raise Refusal("duplicate nullifier", height, pool, index, ordinal)
                    seen[pool].add(nf)
                    additions[pool].append(Event(pool, height - 1, height, index, ordinal,
                        len(parent[pool].commitments) + len(additions[pool]), nf,
                        bytes.fromhex(row["cmx"]["wireHex"]), (start, stop), bundle_span,
                        _span(row), _span(row["nullifier"]), _span(row["cmx"])))
        states = {}
        for pool in POOLS:
            old = parent[pool]
            activation = self._activation[pool]
            active = activation is not None and height >= activation
            events = additions[pool]
            if not active:
                states[pool] = old
                continue
            commitments, result, nullifiers, history = old.commitments, old.root, old.nullifiers, old.events
            if events:
                commitments += tuple(event.cmx for event in events)
                result = self._root(pool, commitments)
                added = dict(nullifiers)
                added.update((event.nullifier, event.nullifier) for event in events)
                nullifiers = _frozen(added)
                history += tuple(events)
            anchors = old.anchors if result in old.anchors else _frozen({**old.anchors, result: result})
            states[pool] = PoolState(True, history, nullifiers, commitments, result,
                                    anchors, old.registrations + (Registration(height, result, commitments),))
        cut = Cut(height, _frozen(states))
        self._blocks.append(raw)
        self._cuts.append(cut)
        return cut


def replay(blocks, profile: dict, *, root_name: str, root: Root, initial_roots: Mapping[str, bytes]) -> History:
    """Build from the full positive-height original block sequence."""
    history = History(profile, root_name=root_name, root=root, initial_roots=initial_roots)
    for raw in blocks:
        history.append(raw)
    return history
