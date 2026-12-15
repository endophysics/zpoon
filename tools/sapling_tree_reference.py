"""Independent interval-tree and CDataStream expectations for Sapling.

The tree is evaluated by interval bisection, not frontier append/carry.  A
supplied frontier describes opaque completed prefix intervals and is not an
ancestry claim.  Callers supply the compression primitive; using the native
Pedersen provider challenges tree mechanics, not that provider's cryptography.
"""
from functools import cache
from dataclasses import dataclass
from typing import Callable, Sequence

DEPTH = 32
CAPACITY = 1 << DEPTH
Q = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
DOMAIN = "Zcash_PH"
UNCOMMITTED = 1


def raw_node(value: int) -> bytes:
    if type(value) is not int or not 0 <= value < Q:
        raise ValueError("noncanonical Sapling node")
    return value.to_bytes(32, "little")


def read_node(data: bytes) -> int:
    if len(data) != 32:
        raise ValueError("node width")
    value = int.from_bytes(data, "little")
    raw_node(value)
    return value


def compression_message(level: int, left: int, right: int) -> bytes:
    """Bottom-up level, then 255 bits per child, exactly 516 bits total."""
    if type(level) is not int or not 0 <= level < DEPTH:
        raise ValueError("invalid level")
    raw_node(left)
    raw_node(right)
    return (level | (left << 6) | (right << 261)).to_bytes(65, "little")


def decode_frontier(data: bytes, depth: int = DEPTH, *, canonical: bool = True):
    """Read the selected first-party adapter domain; return count and intervals.

    Reader accepts redundant *absent* trailing parent slots on nonempty trees;
    canonical writer does not.  Empty trees must have zero parent slots.
    """
    if not 1 <= depth <= DEPTH:
        raise ValueError("depth")
    pos = 0

    def option():
        nonlocal pos
        if pos >= len(data):
            raise ValueError("truncated option")
        tag = data[pos]
        pos += 1
        if tag == 0:
            return None
        if tag != 1:
            raise ValueError("invalid option")
        value = read_node(data[pos:pos + 32])
        pos += 32
        return value

    left, right = option(), option()
    if pos >= len(data):
        raise ValueError("truncated parent count")
    size = data[pos]
    pos += 1
    # Parent count is < 32, so any extended CompactSize is noncanonical or too large.
    if size >= depth:
        raise ValueError("parent count")
    parents = [option() for _ in range(size)]
    if pos != len(data):
        raise ValueError("trailing bytes")
    if left is None:
        if right is not None or size:
            raise ValueError("empty geometry")
        return 0, {}
    if canonical and parents and parents[-1] is None:
        raise ValueError("noncanonical parent extent")
    position = (right is not None) + sum(1 << (i + 1) for i, value in enumerate(parents) if value is not None)
    intervals = {(position, 1): right if right is not None else left}
    if right is not None:
        intervals[(position - 1, 1)] = left
    for i, value in enumerate(parents):
        if value is not None:
            width = 1 << (i + 1)
            intervals[((position // width) - 1) * width, width] = value
    return position + 1, intervals


def encode_frontier(count: int, node_at: Callable[[int, int], int], depth: int = DEPTH) -> bytes:
    if not 0 <= count <= 1 << depth:
        raise ValueError("capacity")
    if count == 0:
        return b"\x00\x00\x00"
    position = count - 1
    def present(value):
        return b"\x01" + raw_node(value)
    if position & 1:
        result = present(node_at(position - 1, 1)) + present(node_at(position, 1))
    else:
        result = present(node_at(position, 1)) + b"\x00"
    extent = max(0, position.bit_length() - 1)
    result += bytes([extent])
    for i in range(extent):
        width = 1 << (i + 1)
        result += (present(node_at((position // width - 1) * width, width))
                   if position & width else b"\x00")
    return result


@dataclass(frozen=True)
class Observation:
    count: int
    position: int | None
    root: str
    frontier: str

    def as_dict(self):
        return dict(count=self.count, position=self.position, root=self.root, frontier=self.frontier)


class PerfectTree:
    def __init__(self, leaves: Sequence[int], compress: Callable[[int, int, int], int], *,
                 depth: int = DEPTH, parent_frontier: bytes = b"\x00\x00\x00"):
        offset, supplied = decode_frontier(parent_frontier, depth)
        leaves = tuple(leaves)
        for leaf in leaves:
            raw_node(leaf)
        self.depth, self.count = depth, offset + len(leaves)
        if self.count > 1 << depth:
            raise ValueError("capacity")

        @cache
        def empty(width):
            if width == 1:
                return UNCOMMITTED
            child = empty(width // 2)
            result = compress(width.bit_length() - 2, child, child)
            raw_node(result)
            return result

        @cache
        def interval(start, width):
            if (start, width) in supplied:
                return supplied[start, width]
            if start >= self.count:
                return empty(width)
            if width == 1:
                if start < offset:
                    raise ValueError("prefix interval unavailable")
                return leaves[start - offset]
            half = width // 2
            result = compress(width.bit_length() - 2, interval(start, half), interval(start + half, half))
            raw_node(result)
            return result

        self.empty, self.interval = empty, interval

    def observe(self):
        root = self.interval(0, 1 << self.depth)
        return Observation(self.count, self.count - 1 if self.count else None,
                           raw_node(root)[::-1].hex(),
                           encode_frontier(self.count, self.interval, self.depth).hex())


def toy_compression(level: int, left: int, right: int) -> int:
    return (3 + 17 * level + 13 * left + 31 * right) % Q
