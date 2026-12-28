"""Independent Sprout raw-node, CDataStream frontier and original-source oracle.

This produces expected data, not native or Lean observations. Display hex is
used only at transport boundaries, never as the compression input encoding.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from struct import pack, unpack

from mixed_block_reference import evaluate

DEPTH = 29
ZERO = bytes(32)
MASK = (1 << 32) - 1
IV = (0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19)
K = (
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
)


class Refusal(ValueError):
    """An independent model refusal, never a proof-verifier verdict."""


def _rotate(word: int, n: int) -> int:
    return (word >> n) | ((word << (32 - n)) & MASK)


def _sigma(word: int, x: int, y: int, z: int) -> int:
    return _rotate(word, x) ^ _rotate(word, y) ^ _rotate(word, z)


@lru_cache(maxsize=16384)
def compress(left: bytes, right: bytes, iv: tuple[int, ...] = IV) -> bytes:
    if len(left) != 32 or len(right) != 32:
        raise ValueError("Sprout compression needs two raw nodes")
    words = list(unpack(">16I", left + right))
    for i in range(16, 64):
        x, y = words[i - 15], words[i - 2]
        lo = _rotate(x, 7) ^ _rotate(x, 18) ^ (x >> 3)
        hi = _rotate(y, 17) ^ _rotate(y, 19) ^ (y >> 10)
        words.append((words[i - 16] + lo + words[i - 7] + hi) & MASK)
    a, b, c, d, e, f, g, h = iv
    for k, w in zip(K, words, strict=True):
        t1 = h + _sigma(e, 6, 11, 25) + ((e & f) ^ (~e & g)) + k + w
        t2 = _sigma(a, 2, 13, 22) + ((a & b) ^ (a & c) ^ (b & c))
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return pack(">8I", *((initial + value) & MASK
                         for initial, value in zip(iv, (a, b, c, d, e, f, g, h), strict=True)))


@lru_cache(maxsize=DEPTH + 1)
def empty_root(depth: int) -> bytes:
    if not depth:
        return ZERO
    child = empty_root(depth - 1)
    return compress(child, child)


def ordered_root(leaves: tuple[bytes, ...], depth: int = DEPTH) -> bytes:
    """Independent recursive full-tree definition; absent regions are pruned."""
    if len(leaves) > 1 << depth:
        raise Refusal("capacity")

    def subtree(start: int, level: int) -> bytes:
        if start >= len(leaves):
            return empty_root(level)
        if level == 0:
            return leaves[start]
        half = 1 << (level - 1)
        return compress(subtree(start, level - 1), subtree(start + half, level - 1))

    return subtree(0, depth)


def display(node: bytes) -> str:
    return node[::-1].hex()


def undisplay(text: str) -> bytes:
    node = bytes.fromhex(text)[::-1]
    if len(node) != 32 or display(node) != text:
        raise Refusal("display hash")
    return node


@dataclass(frozen=True)
class Frontier:
    """Newest leaf and the complete subtrees to its left, by level."""

    leaf: bytes | None = None
    left: tuple[bytes | None, ...] = ()
    depth: int = DEPTH

    @property
    def count(self) -> int:
        return 0 if self.leaf is None else 1 + sum(1 << i for i, node in enumerate(self.left) if node is not None)

    @property
    def root(self) -> bytes:
        if self.leaf is None:
            return empty_root(self.depth)
        node = self.leaf
        for level in range(self.depth):
            left = self.left[level] if level < len(self.left) else None
            node = compress(node, empty_root(level)) if left is None else compress(left, node)
        return node

    def append(self, leaves: tuple[bytes, ...]) -> Frontier:
        if self.count + len(leaves) > 1 << self.depth:
            raise Refusal("capacity")
        previous, left = self.leaf, list(self.left)
        for leaf in leaves:
            if len(leaf) != 32:
                raise Refusal("leaf width")
            if previous is not None:
                for level, sibling in enumerate(left):
                    if sibling is None:
                        left[level] = previous
                        break
                    previous = compress(sibling, previous)
                    left[level] = None
                else:
                    left.append(previous)
            previous = leaf
        return Frontier(previous, tuple(left), self.depth)

    def encode(self) -> bytes:
        def option(node: bytes | None) -> bytes:
            return b"\x00" if node is None else b"\x01" + node

        if self.leaf is None:
            return bytes(3)
        paired = bool(self.left and self.left[0] is not None)
        parents = self.left[1:]
        return (option(self.left[0] if paired else self.leaf) + option(self.leaf if paired else None)
                + bytes([len(parents)]) + b"".join(map(option, parents)))

    def observe(self) -> dict:
        return {"root": display(self.root), "frontier": self.encode().hex(), "leafCount": self.count}


def read(raw: bytes, depth: int = DEPTH) -> Frontier:
    at = 0

    def take(n: int) -> bytes:
        nonlocal at
        if at + n > len(raw):
            raise Refusal("truncated frontier")
        value = raw[at:at + n]
        at += n
        return value

    def option() -> bytes | None:
        tag = take(1)[0]
        if tag > 1:
            raise Refusal("frontier option")
        return take(32) if tag else None

    a, b = option(), option()
    count = take(1)[0]
    if count >= depth:
        # Every admissible count fits the single-byte CompactSize form.
        raise Refusal("frontier depth")
    parents = [option() for _ in range(count)]
    if at != len(raw):
        raise Refusal("trailing frontier")
    if a is None:
        if b is not None or count:
            raise Refusal("empty frontier geometry")
        return Frontier(depth=depth)
    left = [a if b is not None else None, *parents]
    while left and left[-1] is None:
        left.pop()
    return Frontier(b if b is not None else a, tuple(left), depth)


def checked(snapshot: dict) -> Frontier:
    frontier = read(bytes.fromhex(snapshot["frontier"]))
    if snapshot["leafCount"] != frontier.count:
        raise Refusal("frontier count")
    if undisplay(snapshot["root"]) != frontier.root:
        raise Refusal("frontier root")
    return frontier


def original(raw: bytes) -> dict:
    block = evaluate({"id": "sprout-source", "job": 0, "sourceHex": raw.hex(), "start": 0,
                      "limit": len(raw), "parentHistoryRoot": None})
    transactions, leaves = [], []
    for ordinal, (occurrence, tx) in enumerate(zip(block["occurrences"], block["block"]["transactions"], strict=True)):
        splits = []
        for index, js in enumerate(tx["joinSplits"]):
            commitments = js["commitments"]
            splits.append({"anchor": js["anchor"], "commitments": commitments, "nullifiers": js["nullifiers"]})
            for i, cm in enumerate(commitments):
                leaves.append({"txIndex": ordinal, "joinSplitIndex": index, "commitmentIndex": i, "value": cm})
        transactions.append({"txIndex": ordinal, "format": occurrence["format"], "txid": tx["hash"], "splits": splits})
    return {"blockHash": block["block"]["hash"], "parentHash": block["block"]["parentHash"],
            "rawSha256": block["block"]["rawSha256"], "occurrences": block["occurrences"],
            "transactions": transactions, "leaves": leaves}


def construct(source: dict, current: dict, anchors: list[dict], *, selection: str = "zebra") -> dict:
    """Model both exact native alias policies, which are not equivalent in general."""
    if selection not in {"zebra", "modern", "replace"}:
        raise ValueError("unknown Sprout anchor policy")
    known: dict[str, Frontier] = {}
    for anchor in anchors:
        if anchor["root"] in known:
            raise Refusal("duplicate anchor root")
        known[anchor["root"]] = checked(anchor)
    before = checked(current)
    leaves = tuple(undisplay(row["value"]) for row in source["leaves"])
    global_tree = before.append(leaves).observe() if leaves else current
    rows = []
    for tx in source["transactions"]:
        intermediates: dict[str, Frontier] = {}
        for i, js in enumerate(tx["splits"]):
            anchor = js["anchor"]
            if selection == "modern":
                selected = known.get(anchor, intermediates.get(anchor))
            else:
                selected = intermediates.get(anchor, known.get(anchor))
            if selected is None:
                raise Refusal(f"missing anchor at {tx['txIndex']}:{i}")
            next_tree = selected.append(tuple(map(undisplay, js["commitments"])))
            before, after = selected.observe(), next_tree.observe()
            rows.append({"txIndex": tx["txIndex"], "joinSplitIndex": i,
                         "inputRoot": before["root"], "inputFrontier": before["frontier"],
                         "inputLeafCount": before["leafCount"], "outputRoot": after["root"],
                         "outputFrontier": after["frontier"], "outputLeafCount": after["leafCount"]})
            if selection == "replace":
                intermediates[after["root"]] = next_tree
            elif selection == "zebra" or after["root"] not in known:
                intermediates.setdefault(after["root"], next_tree)
    return {"global": global_tree, "trace": rows}
