"""Frozen structural witnesses for ordering, output flags, and the late V6 pool."""
from __future__ import annotations

from mixed_block_cases import PREFIX_BYTES, _block, _header, _orchard_action, _v1, _v6, _v6_component
from historical_note_tree_reference import Q, raw_node


def cases():
    orchard, ironwood = "orchard", "ironwood"
    v5_tag = 8
    v5 = _orchard_action(v5_tag, 9, 1)
    v5_site = 25 + 96
    v5_leaf = bytes(range(v5_tag + 96, v5_tag + 128))
    old = (v5, {orchard: [(v5_site, v5_leaf, 1)]})
    absent = (_v1(1), {})
    empty = (_v6(), {})
    header = _v6()[:-2]  # Omit the two empty component count bytes.

    def component(pool, offset, leaves, flags):
        tag = 0x11 if pool == orchard else 0x22
        fields = [raw_node(leaf) for leaf in leaves]
        effects = [bytes([tag]) * 96 + field + bytes([tag + 1]) * 692 for field in fields]
        data = _v6_component(effects, tag=tag, flags=flags, balance=0)
        sites = [(offset + 1 + 820 * i + 96, field, flags) for i, field in enumerate(fields)]
        return data, sites

    def v6(apple, wood):
        a, a_sites = component(orchard, len(header), apple, 0)
        i, i_sites = component(ironwood, len(header) + len(a), wood, 4)
        return header + a + i, {orchard: a_sites, ironwood: i_sites}

    both = v6([2, 0, 2], [Q - 1, Q - 1])
    late = v6([], [5])
    for id_, txs in (
        ("v5-absent-and-disabled-output", (absent, old, absent)),
        ("v6-repeated-disabled-output-and-late-ironwood", (absent, old, both, empty, late)),
        ("v6-reordered-with-absent-components", (late, empty, both, old, absent)),
    ):
        start = len(PREFIX_BYTES)
        raw = _block([tx for tx, _ in txs])
        request = {"sourceHex": (PREFIX_BYTES + raw + b"\x02\xa1").hex(), "start": start,
                   "limit": start + len(raw), "orchardCount": 7, "ironwoodCount": 13}
        expect = {orchard: [], ironwood: []}
        position = start + len(_header()) + 1
        for tx_index, (tx, sites) in enumerate(txs):
            for pool, ordered in sites.items():
                for action, (relative, field, flags) in enumerate(ordered):
                    node = position + relative
                    assert raw[node - start:node - start + 32] == field
                    expect[pool].append({"tx": tx_index, "action": action, "flags": flags,
                                         "position": request[pool + "Count"] + len(expect[pool]),
                                         "span": [node, node + 32], "wire": field.hex(), "value": field[::-1].hex()})
            position += len(tx)
        yield id_, request, {"result": expect, "trace": []}
