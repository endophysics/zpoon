"""Independent original-byte transparent occurrences, lifetimes and signing contexts.

This is not a block validator. Shielded fields are used only by the maintained
format/identity/digest readers; no proof, signature, chain commitment, PoW or
public-chain assertion follows. Caller-chosen transaction IDs belong only to
``replay_component``; ``replay_original`` computes every ID from original bytes.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from itertools import chain, islice
from types import MappingProxyType
from typing import Iterable, Mapping

import mixed_block_reference as mixed
import zip229_reference as v6
import zip244_reference as v5

Point = tuple[str, int]  # Display-order hash, serialized UInt32 output ordinal.
Output = tuple[int, bytes]
Cut = tuple[int, int, int, int]  # Height, tx ordinal, phase (input=0, output=1), ordinal.
NULL: Point = ("00" * 32, 0xffffffff)
MAX_SCRIPT_BYTES = 10_000
INITIAL_PREFIX = bytes(32)


class Refusal(ValueError):
    """A chronological/source-domain refusal, not an observed consensus verdict."""

    def __init__(self, reason: str, cut: Cut):
        super().__init__(f"{reason} at {cut}")
        self.reason, self.cut = reason, cut


@dataclass(frozen=True)
class Transaction:
    txid: str
    version_word: int
    format: str
    inputs: tuple[Point, ...]
    outputs: tuple[Output, ...]
    interval: tuple[int, int]

    @property
    def coinbase(self) -> bool:
        return self.inputs == (NULL,)

    @property
    def version(self) -> int:
        return self.version_word & 0x7fffffff

    def record(self, ordinal: int) -> dict:
        return {"transactionOrdinal": ordinal, "transactionId": self.txid, "interval": list(self.interval),
                "format": self.format, "versionWord": self.version_word, "originVersion": self.version,
                "coinbase": self.coinbase, "inputs": [{"prevHash": hash_, "index": index} for hash_, index in self.inputs],
                "outputs": [{"outputOrdinal": index, "value": value, "scriptPubKey": script.hex()}
                            for index, (value, script) in enumerate(self.outputs)]}


@dataclass(frozen=True)
class Block:
    block_hash: str
    parent_hash: str
    raw_sha256: str
    transactions: tuple[Transaction, ...]
    raw: bytes | None = None  # Component inputs do not assert original-byte provenance.
    header_stop: int | None = None

    def record(self, height: int) -> dict:
        return {"height": height, "blockHash": self.block_hash, "parentHash": self.parent_hash,
                "rawSha256": self.raw_sha256}


@dataclass(frozen=True)
class Coin:
    point: Point
    output: Output
    origin: Cut
    coinbase: bool
    origin_version: int

    def record(self) -> dict:
        return {"hash": self.point[0], "index": self.point[1], "value": self.output[0],
                "scriptPubKey": self.output[1].hex(), "originHeight": self.origin[0],
                "coinbase": self.coinbase, "originVersion": self.origin_version}


@dataclass(frozen=True)
class Lifetime:
    coin: Coin
    consumed: Cut | None

    def live_before(self, cut: Cut) -> bool:
        return self.coin.origin < cut and (self.consumed is None or cut <= self.consumed)


@dataclass(frozen=True)
class Trace:
    blocks: tuple[Block, ...]
    lives: tuple[Lifetime, ...]
    contexts: Mapping[tuple[int, int], tuple[Coin, ...]]  # Includes the empty coinbase placeholder.
    deltas: tuple[int, ...]  # Per-block transparent accounting; genesis is not an insertion.
    prefix_ids: tuple[str, ...]
    scope: str

    def at(self, cut: Cut) -> tuple[Coin, ...]:
        """All and only exact live occurrences at this cut, sorted by key, not creation."""
        return tuple(sorted((life.coin for life in self.lives if life.live_before(cut)),
                            key=lambda coin: coin.point))

    def boundary(self, height: int) -> tuple[Coin, ...]:
        if not 0 <= height < len(self.blocks):
            raise IndexError(height)
        return self.at((height + 1, 0, 0, 0))

    def key_universe(self, height: int) -> tuple[Point, ...]:
        """Original finite query domain incl. skipped, genesis, and spent outputs.

        Full snapshot enumeration must still detect invented keys outside this set.
        """
        if not 0 <= height < len(self.blocks):
            raise IndexError(height)
        return tuple(sorted({(tx.txid, index) for block in islice(self.blocks, height + 1)
                             for tx in block.transactions for index in range(len(tx.outputs))}))

    def origin(self, coin: Coin) -> dict:
        height, tx_ordinal, _, index = coin.origin
        block = self.blocks[height]
        tx = block.transactions[tx_ordinal]
        return block.record(height) | {"transactionOrdinal": tx_ordinal, "transactionId": tx.txid,
                                      "transactionInterval": list(tx.interval), "outputOrdinal": index}

    def context(self, height: int, tx_ordinal: int) -> dict:
        block = self.blocks[height]
        tx = block.transactions[tx_ordinal]
        return block.record(height) | {"parentPrefixSha256": self.prefix_ids[height - 1] if height else None,
            "transactionOrdinal": tx_ordinal, "transactionId": tx.txid,
            "transactionInterval": list(tx.interval), "versionWord": tx.version_word,
            "inputs": [{"inputOrdinal": index, "coin": coin.record(), "origin": self.origin(coin)}
                       for index, coin in enumerate(self.contexts[height, tx_ordinal])]}


def _display(raw: bytes) -> str:
    return raw[::-1].hex()


def _sha256d(raw: bytes | memoryview) -> bytes:
    return sha256(sha256(raw).digest()).digest()


def read_original(raw: bytes) -> Block:
    """Exact whole-block framing and per-ordinal computed V1--V6 identity.

    The two modern digest readers give original fields and the applicable ID
    tree. Legacy framing supplies the same fields; identity hashes the exact
    transaction interval, not a reconstruction or a projected DTO.
    """
    header_stop, header = mixed._header(raw, 0, len(raw))
    reader = mixed._Reader(raw, header_stop, len(raw))
    count, _, _ = reader.count("block transaction", 10)
    source = memoryview(raw)
    transactions = []
    for _ in range(count):
        start = reader.at
        word = int.from_bytes(source[start:start + 4], "little")
        if word in (mixed.V5_WORD, mixed.V6_WORD):
            reference, format_ = (v5, "v5") if word == mixed.V5_WORD else (v6, "v6")
            tx = reference.parse(raw, start, len(raw))
            stop = tx.stop
            inputs = tuple((_display(row.outpoint[:32]), int.from_bytes(row.outpoint[32:], "little"))
                           for row in tx.inputs)
            outputs = tuple((int.from_bytes(row.value, "little", signed=True), row.script_pub_key)
                            for row in tx.outputs)
            txid = _display(bytes.fromhex(reference.txid_tree(tx)["digest"]))
        else:
            format_, stop, fields, _ = mixed._parse_old(raw, start, len(raw))
            inputs = tuple((row["prevHash"], row["index"]) for row in fields["inputs"])
            outputs = tuple((row["value"], bytes.fromhex(row["scriptPubKey"])) for row in fields["outputs"])
            txid = _display(_sha256d(source[start:stop]))
        reader.at = stop
        transactions.append(Transaction(txid, word, format_, inputs, outputs, (start, stop)))
    if reader.at != len(raw):
        raise ValueError(f"trailing original block bytes at {reader.at}")
    return Block(_display(_sha256d(source[:header_stop])), header["parentHash"], sha256(raw).hexdigest(),
                 tuple(transactions), raw, header_stop)


def _eligible(output: Output) -> bool:
    script = output[1]
    return len(script) <= MAX_SCRIPT_BYTES and not script.startswith(b"\x6a")


def _replay(blocks: Iterable[Block], genesis_hash: str, genesis_raw_sha256: str,
            maturity: int, max_money: int, scope: str) -> Trace:
    blocks = tuple(blocks)
    if not blocks or (blocks[0].block_hash, blocks[0].raw_sha256) != (genesis_hash, genesis_raw_sha256):
        raise Refusal("wrong genesis occurrence", (0, 0, 0, 0))
    live: dict[Point, Coin] = {}
    creations: list[Coin] = []
    consumed: dict[Cut, Cut] = {}
    contexts: dict[tuple[int, int], tuple[Coin, ...]] = {}
    deltas = []
    prefix_ids = []
    prefix = INITIAL_PREFIX
    for height, block in enumerate(blocks):
        opening = (height, 0, 0, 0)
        if block.parent_hash != (blocks[height - 1].block_hash if height else NULL[0]):
            raise Refusal("wrong parent occurrence", opening)
        prefix = sha256(prefix + bytes.fromhex(block.raw_sha256)).digest()
        prefix_ids.append(prefix.hex())
        txids = {tx.txid for tx in block.transactions}
        if len(txids) != len(block.transactions):
            raise Refusal("duplicate transaction ID in block", opening)
        if not block.transactions or not block.transactions[0].coinbase:
            raise Refusal("missing leading coinbase", opening)
        if not height:
            if len(block.transactions) != 1:
                raise Refusal("unexpected genesis transaction", opening)
            contexts[0, 0] = ()
            deltas.append(0)
            continue
        if not txids.isdisjoint(hash_ for hash_, _ in live):
            raise Refusal("parent transaction ID not vacant", opening)
        delta = 0
        for tx_ordinal, tx in enumerate(block.transactions):
            previous = []
            input_total = 0
            if tx_ordinal:
                for index, point in enumerate(tx.inputs):
                    cut = (height, tx_ordinal, 0, index)
                    if point == NULL:
                        raise Refusal("ordinary null input", cut)
                    coin = live.get(point)
                    if coin is None:
                        raise Refusal("input lacks live occurrence", cut)
                    if coin.coinbase and coin.origin[0] + maturity > height:
                        raise Refusal("immature coinbase occurrence", cut)
                    input_total += coin.output[0]
                    if input_total > max_money:
                        raise Refusal("input sum exceeds money range", cut)
                    consumed[coin.origin] = cut
                    del live[point]
                    previous.append(coin)
            contexts[height, tx_ordinal] = tuple(previous)
            delta -= input_total
            for index, output in enumerate(tx.outputs):
                cut = (height, tx_ordinal, 1, index)
                if not 0 <= output[0] <= max_money:
                    raise Refusal("output outside money range", cut)
                delta += output[0]
                if not _eligible(output):
                    continue
                if index > NULL[1]:
                    raise Refusal("output index exceeds UInt32", cut)
                point = tx.txid, index
                if point in live:
                    raise Refusal("output replaces live occurrence", cut)
                coin = Coin(point, output, cut, tx_ordinal == 0, tx.version)
                creations.append(coin)
                live[point] = coin
        deltas.append(delta)
    return Trace(blocks, tuple(Lifetime(coin, consumed.get(coin.origin)) for coin in creations), MappingProxyType(contexts),
                 tuple(deltas), tuple(prefix_ids), scope)


def replay_original(raw_blocks: Iterable[bytes], *, genesis: bytes, maturity: int, max_money: int) -> Trace:
    """Genesis-relative original-byte chronology, conditional on source/admitted history."""
    raw_blocks = iter(raw_blocks)
    first = next(raw_blocks, None)
    if first != genesis:
        raise Refusal("wrong genesis bytes", (0, 0, 0, 0))
    original_genesis = read_original(genesis)
    return _replay(chain((original_genesis,), map(read_original, raw_blocks)), original_genesis.block_hash,
                   original_genesis.raw_sha256, maturity, max_money, "original-byte-model")


def replay_component(blocks: Iterable[Block], *, genesis: Block, maturity: int, max_money: int) -> Trace:
    """Admissibility of transparent effects only, with explicitly supplied IDs."""
    return _replay(blocks, genesis.block_hash, genesis.raw_sha256, maturity, max_money, "source-component-model")


def signing(trace: Trace, height: int, tx_ordinal: int, *, target: str,
            input_index: int | None, hash_type: int | None) -> dict:
    """Independent digest of this exact model vector, not a Script-request assertion."""
    block = trace.blocks[height]
    tx = block.transactions[tx_ordinal]
    if trace.scope != "original-byte-model" or block.raw is None or tx.format not in ("v5", "v6"):
        raise ValueError("a V5/V6 original-byte signing occurrence is required")
    reference = v5 if tx.format == "v5" else v6
    request = {"target": target, "inputIndex": input_index, "hashType": hash_type,
               "previousOutputs": [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}
                                   for coin in trace.contexts[height, tx_ordinal]]}
    digest = reference.signature_tree(reference.parse(block.raw, *tx.interval), request)["digest"]
    selected = None if input_index is None else trace.context(height, tx_ordinal)["inputs"][input_index]
    return {"request": request, "selectedInput": selected, "digest": digest}
