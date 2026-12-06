"""Independent typed History node, leaf-work, and construction outcomes."""

from dataclasses import dataclass, replace
from pathlib import Path


_U64_MAX = (1 << 64) - 1
_U256 = 1 << 256
_TARGET2_BITS = 0x03000002  # exponent 3, mantissa 2; retain this original, non-normalized word
_TARGET2_WORK = _U256 // 3
_WORK_SLICE = slice(112, 144)
_POOL_NAMES = ("sapling", "orchard", "ironwood")
_COMPACT_EDGES = {
    252: "fc", 253: "fdfd00", 65535: "fdffff", 65536: "fe00000100",
    0xFFFFFFFF: "feffffffff", 0x100000000: "ff0000000001000000",
    _U64_MAX: "ffffffffffffffffff",
}
_OUT_OF_RANGE = {"error": "outOfRange"}


def _le(word: int, width: int) -> bytes:
    return word.to_bytes(width, "little")


def _compact(word: int) -> bytes:
    if word <= 252:
        return bytes([word])
    if word <= 0xFFFF:
        return b"\xfd" + _le(word, 2)
    if word <= 0xFFFFFFFF:
        return b"\xfe" + _le(word, 4)
    return b"\xff" + _le(word, 8)


@dataclass(frozen=True)
class _Pool:
    first: bytes
    last: bytes
    count: int

    def metadata(self) -> dict:
        return {"firstRoot": self.first.hex(), "lastRoot": self.last.hex(), "count": self.count}


@dataclass(frozen=True)
class _Node:
    commitment: bytes
    times: tuple[int, int]
    bits: tuple[int, int]
    heights: tuple[int, int]
    work: int
    pools: tuple[_Pool, ...]

    def _named(self, fields: list) -> dict:
        return dict(zip(_POOL_NAMES, fields + [None] * (len(_POOL_NAMES) - len(fields))))

    def counts(self) -> dict:
        return self._named([pool.count for pool in self.pools])

    def metadata(self) -> dict:
        return {
            "commitment": self.commitment.hex(), "times": list(self.times),
            "bits": list(self.bits), "heights": list(self.heights),
            "work": self.work, **self._named([pool.metadata() for pool in self.pools]),
        }

    def preimage(self, compact=_compact) -> bytes:
        sapling, *extensions = self.pools
        return b"".join((
            self.commitment, *(_le(word, 4) for word in self.times + self.bits),
            sapling.first, sapling.last, _le(self.work, 32),
            *(compact(height) for height in self.heights), compact(sapling.count),
            *(pool.first + pool.last + compact(pool.count) for pool in extensions),
        ))


def _fixture(version: int, *, right: bool = False) -> _Node:
    if right:
        return _Node(b"\x11" * 32, (0x12345679,) * 2, (_TARGET2_BITS,) * 2, (18, 18), 0x0304,
                     tuple(_Pool(bytes([b]) * 32, bytes([b]) * 32, n)
                           for b, n in [(0x22, 2), (0x32, 4), (0x42, 6)][:version]))
    return _Node(b"\x10" * 32, (0x12345678,) * 2, (_TARGET2_BITS,) * 2, (17, 17), 0x0102,
                 tuple(_Pool(bytes([b]) * 32, bytes([b]) * 32, n)
                       for b, n in [(0x21, 3), (0x31, 5), (0x41, 7)][:version]))


def _wire(node: _Node, raw: bytes) -> dict:
    return {"preimage": raw.hex(),
            "reader": {"node": node.metadata(), "position": len(raw) + 1,
                       "limit": len(raw) + 3, "remaining": 2},
            "shortView": {"error": "truncated"}}


def _parent(left: _Node, right: _Node) -> _Node:
    return _Node(b"\xa1" * 32, (left.times[0], right.times[1]), (left.bits[0], right.bits[1]),
                 (left.heights[0], right.heights[1]), (left.work + right.work) % _U256,
                 tuple(_Pool(a.first, b.last, a.count + b.count)
                       for a, b in zip(left.pools, right.pools, strict=True)))


def _construction(version: int, left: _Node, right: _Node, parent: _Node) -> dict:
    def request(role: str, message: bytes) -> dict:
        return {"role": role, "start": 0, "leaves": 2,
                "branch": 0x10203040 + version, "message": message.hex()}

    carry = request("carry", left.preimage() + right.preimage())
    # The children are hashable; the overflowing parent cannot feed the root hash.
    if any(pool.count > _U64_MAX for pool in parent.pools):
        return {"result": _OUT_OF_RANGE, "requests": [carry]}
    return {
        "result": {"leaves": 2, "nodes": 3, "positions": [2],
                   "peaks": [parent.metadata()], "root": "b2" * 32},
        "requests": [carry, request("root", parent.preimage())],
    }


def _target2_case(version: int, work: int) -> dict:
    made = replace(_fixture(version), work=work)
    return {"id": f"v{version}-leaf-target2", "inputBits": _TARGET2_BITS,
            "leaf": made.metadata(), "wire": _wire(made, made.preimage())}


def _cases():
    for version in (1, 2, 3):
        prefix = f"v{version}-"
        left, right = _fixture(version), _fixture(version, right=True)
        for value, word in _COMPACT_EDGES.items():
            node = replace(left, heights=(value, value),
                           pools=tuple(replace(pool, count=value) for pool in left.pools))
            yield {"id": f"{prefix}compact-{value}",
                   "wire": _wire(node, node.preimage(lambda _: bytes.fromhex(word)))}
        for name in ("first-height", "last-height", *_POOL_NAMES[:version]):
            yield {"id": f"{prefix}compact-overflow-{name}", "wire": _OUT_OF_RANGE}
        directional = replace(
            left, times=(0x12345678, 0x12345679), bits=(_TARGET2_BITS, 0x03000003), heights=(17, 18),
            pools=tuple(replace(a, last=b.last) for a, b in zip(left.pools, right.pools, strict=True)),
        )
        raw = directional.preimage()
        yield {"id": f"{prefix}reader-directional", "wire": _wire(directional, raw)}
        for value, word in {252: "fdfc00", 65535: "feffff0000",
                            0xFFFFFFFF: "ffffffffff00000000"}.items():
            yield {"id": f"{prefix}compact-nonminimal-{value}",
                   "preimage": (raw[:144] + bytes.fromhex(word) + raw[145:]).hex(),
                   "reader": {"error": "nonCanonical"}}
        full = replace(left, work=_U256 - 1)
        yield {"id": f"{prefix}uint256-{_U256 - 1}", "wire": _wire(full, full.preimage())}
        yield {"id": f"{prefix}uint256-{_U256}", "wire": _OUT_OF_RANGE}
        for i, name in enumerate(_POOL_NAMES[:version]):
            for label, total in (("max", _U64_MAX), ("overflow", _U64_MAX + 1)):
                counts = list(left.pools)
                counts[i] = replace(counts[i], count=total - right.pools[i].count)
                counted = replace(left, pools=tuple(counts))
                parent = _parent(counted, right)
                yield {"id": f"{prefix}count-{name}-{label}",
                       "leftCounts": counted.counts(), "rightCounts": right.counts(),
                       "mergedCounts": parent.counts(),
                       "construction": _construction(version, counted, right, parent)}
        for label, operand in (("nonwrapping", left), ("wrapping", replace(left, work=_U256 - 2))):
            # Integer addition gives 0x0406 without overflow, or 2**256 + 0x0302.
            # The latter is a typed Lean result, not a native overflow expectation.
            yield {"id": f"{prefix}work-{label}", "operands": [operand.work, right.work],
                   "construction": _construction(version, operand, right, _parent(operand, right))}
        yield _target2_case(version, _TARGET2_WORK)
        for name, bits in (("zero", 0x03000000), ("negative", 0x03800002), ("overflow", 0x21010000)):
            yield {"id": f"{prefix}leaf-{name}", "inputBits": bits,
                   "leaf": _OUT_OF_RANGE, "wire": _OUT_OF_RANGE}


NUMERIC_CASES: list[dict] = list(_cases())


def raw_work_mutation(root: Path, output: Path, arguments) -> dict:
    """Change only the leaf constructor's work operand and check its full observation."""
    from historical_mutation import Edit, isolated_lean, run_bounded
    from history_review_evidence import validate_cases
    from qualification import require

    edits = (Edit(
        "Zcash/Commitments/History/NodeExec.lean", "def makeLeaf (",
        "let some work := Header.Compact.workFor input.bits | throw .outOfRange",
        "let some work := (Header.Compact.workFor input.bits).map (fun _ => input.bits) | throw .outOfRange",
    ),)
    work = output / "raw-work-mutation"
    work.mkdir()
    evidence, commands = {}, []
    altered = {row["id"]: row for row in (_target2_case(v, _TARGET2_BITS) for v in (1, 2, 3))}
    with isolated_lean(root, work, edits, evidence) as mutant:
        run_bounded(mutant, work, "build-history-numeric-imports", [
            str(arguments.lake), "--no-cache", "--fail-fast", "--no-ansi", "build",
            "Zcash.Commitments.History.FrontierExec", "Zcash.Runtime.LegacyIdentity.Sha256",
        ], commands, seconds=100, memory_mib=4096)
        _, stdout, _ = run_bounded(mutant, work, "observe-raw-work", [
            str(arguments.lake), "env", "lean", "Tests/HistoryNumericControls.lean",
        ], commands, seconds=20, memory_mib=4096)
        observed = stdout.read_text(encoding="utf-8")
        checked = validate_cases(observed, [altered.get(row["id"], row) for row in NUMERIC_CASES])
        try:
            validate_cases(observed, NUMERIC_CASES)
        except ValueError as error:
            rejection = str(error)
        else:
            rejection = None
        require(rejection is not None, "unchanged numeric evidence accepted raw nBits as work")
    return {
        "id": "history-raw-work-mutation", "outcome": "behavioral-kill", "executions": 1,
        "commands": commands, "observedCases": len(checked), "rejection": rejection,
        "expectedWork": _TARGET2_WORK, "expectedWorkBytes": _le(_TARGET2_WORK, 32).hex(),
        "observed": [{"id": row["id"], "work": row["leaf"]["work"],
                      "workBytes": bytes.fromhex(row["wire"]["preimage"])[_WORK_SLICE].hex()}
                     for row in checked if row["id"] in altered],
        **evidence,
    }
