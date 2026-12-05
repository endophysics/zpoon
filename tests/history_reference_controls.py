#!/usr/bin/env python3
"""Independent History components; run with python3 tests/history_reference_controls.py."""
from dataclasses import replace
from hashlib import blake2b, sha256
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from historical_nu63_evidence import (HistoryEpoch, HistoryFrontier, HistoryNode, PeakRange, U256,
                                      cache_capacity, history_leaf, history_source, peak_layout, persistent_nodes)
from v6_reference import _action, _sapling_output, _spend, legacy_v1, source_header, v6_bytes

# Independently frozen with a recursive perfect-tree builder, explicit struct-packed
# ZIP fields, and hashlib; also checked by the separate pinned Rust component.
# Tuples are (internal root, SHA256 of concatenated LE32 positions and padded entries).
ANSWERS = {
    1: (
        ("01e76e4d9266fecbe4ed2c361a1f563fce7212153cfd3004a4c4b04ce5848529", "d54c90dc53121f2bc7f4fa14db69412defe343f15eb8af1c28e46f9ddd723c35"),
        ("7a90bdcac2a03895d80d8e28cbf688ca8dfda7bbb1f4980ac1ae1b71262b795a", "72241b193f54d66b4ed9212481acff1f0669954e94e4a561288b2399019f9b4d"),
    ),
    2: (
        ("801f0eca64dda545e5a6ad31681351f41a19187b46b499ec5b564c45df660e09", "cbb97b491b56db8d4b5bd12af521c37b7813c57e193da32ce6970ee0f9a1ca7e"),
        ("f833f4b622bbf4f657b8611b5372d9cada066d5bc91cfac042524c84d014681a", "259b42110bc52143ddf7e2a169b96c02ab79d43c162fbacd012b856f31f0f36b"),
    ),
    3: (
        ("49d26abc447ddb3fcba6ad52d695e845a2b79cecbcf8e9f58fcf53b23c593a03", "994fd5052341c2b210b6e38d5035651e3865056ecd48d4c3a36e6b4ff1343725"),
        ("32766a265517524649c64dceda78868b198c76005dc8dce70a6137e1ff2755c0", "03afe94898f8f4bef589ff2888f1e57318c41296f581e39a5eb690ce37ef10d0"),
    ),
}


def leaf(version, i):
    words = (100 - i).to_bytes(4, "little") + (0x1f001000 + i).to_bytes(4, "little")
    roots = tuple(bytes([80 + 16 * k + i]) * 32 for k in range(version))
    return HistoryNode(bytes([i]) * 32, i + 10, i + 10, words, words, roots, roots, i + 3,
                       tuple((i + k) % 3 for k in range(version)))


class HistoryReferenceControls(unittest.TestCase):
    def test_published_zip221_singleton(self):
        # zcash-test-vectors zip_0221.py, V1 first vector as shipped in zcash_history 0.6.0.
        epoch = HistoryEpoch(1, 4122551051)
        words = (1437395079).to_bytes(4, "little") + (508676804).to_bytes(4, "little")
        roots = (bytes.fromhex("4f60202c937a03631e8ef6bb0ef44ed4abfa38fea80a38b84bd069bf0c8e3d46"),)
        node = HistoryNode(bytes.fromhex("58ae02298ff606ff657cd7075409bb2a2b9db73d5235242448598a2421719f99"),
                           903000, 903000, words, words, roots, roots, 0x032140, (0,))
        root = HistoryFrontier(epoch).append(node).cache()["root"]
        self.assertEqual(bytes.fromhex(root)[::-1].hex(),
                         "44fca9155e0611daa1e05a2b8a89bfacc5073b9a5ccf4aec7bb0a13dd3de2b78")

    def test_all_versions_through_64_leaves(self):
        special = {7: (6, 9, 10), 8: (14,), 9: (14, 15), 11: (14, 17, 18),
                   31: (30, 45, 52, 55, 56), 32: (62,), 33: (62, 63), 64: (126,)}
        for version in (1, 2, 3):
            epoch = HistoryEpoch(version, 0x10203040 + version)
            frontier = HistoryFrontier(epoch)
            with self.assertRaisesRegex(ValueError, "empty"):
                frontier.cache()
            self.assertEqual(peak_layout(0), ())
            for i in range(64):
                n = i + 1
                frontier = frontier.append(leaf(version, i))
                cache = frontier.cache()
                layout = peak_layout(n)
                self.assertEqual(tuple(p.span for p in frontier.peaks), layout)
                self.assertEqual(cache["nodeCount"], sum(2 * p.leaves - 1 for p in layout))
                self.assertEqual([p.node.last_height for p in frontier.peaks],
                                 [9 + p.start + p.leaves for p in layout])
                if n in special:
                    self.assertEqual(tuple(p["index"] for p in cache["peaks"]), special[n])
                if n in (11, 64):
                    entries = b"".join(p["index"].to_bytes(4, "little") + bytes.fromhex(p["entry"])
                                       for p in cache["peaks"])
                    self.assertEqual((bytes.fromhex(cache["root"])[::-1].hex(), sha256(entries).hexdigest()),
                                     ANSWERS[version][n == 64])
                if n == 11:
                    self.assertEqual(layout, (PeakRange(0, 8, 14), PeakRange(8, 2, 17), PeakRange(10, 1, 18)))
                    a, b, c = (p.node for p in frontier.peaks)
                    root = frontier.root_node()
                    self.assertNotEqual(root, a.merge(epoch, b.merge(epoch, c)))
                    self.assertNotEqual(root, c.merge(epoch, b).merge(epoch, a))
                    self.assertEqual(root.first_header, leaf(version, 0).first_header)
                    self.assertEqual(root.last_header, leaf(version, 10).last_header)
                if n == 1:
                    self.assertNotEqual(cache["root"], leaf(version, 0).commitment.hex())
                    padded = bytes.fromhex(cache["peaks"][0]["entry"])
                    self.assertNotEqual(cache["root"], epoch.digest(padded)[::-1].hex())
                if n == 2:
                    root = frontier.root_node()
                    self.assertNotEqual(cache["root"], root.commitment[::-1].hex())
                    self.assertNotEqual(root.commitment, epoch.digest(leaf(version, 0).commitment + leaf(version, 1).commitment))

    def test_omissions_and_epoch_domain(self):
        v1, v2, v3 = (HistoryEpoch(version, 0x10203041) for version in (1, 2, 3))
        message = leaf(3, 0).preimage(v3)
        self.assertEqual(message[:147], leaf(1, 0).preimage(v1))
        self.assertEqual(message[:212], leaf(2, 0).preimage(v2))
        for old in (v1, v2):
            self.assertNotEqual(v3.digest(message), old.digest(leaf(old.format, 0).preimage(old)))
            with self.assertRaisesRegex(ValueError, "format"):
                leaf(3, 0).preimage(old)
        self.assertNotEqual(v3.digest(message), replace(v3, branch=0x41302010).digest(message))
        self.assertNotEqual(v3.digest(message), blake2b(b"ZcashHistory\x41\x30\x20\x10" + message, digest_size=32).digest())

    def test_compact_boundaries_and_work(self):
        edge = ((252, "fc"), (253, "fdfd00"), (65535, "fdffff"), (65536, "fe00000100"),
                (0xffffffff, "feffffffff"), (0x100000000, "ff0000000001000000"),
                (0xffffffffffffffff, "ffffffffffffffffff"))
        for v in (1, 2, 3):
            epoch = HistoryEpoch(v, 42)
            a, b = leaf(v, 0), leaf(v, 1)
            for value, wire in edge:
                node = replace(a, first_height=value, last_height=value, tx_counts=(value,) * v)
                raw, word = node.preimage(epoch), bytes.fromhex(wire)
                self.assertEqual(raw[144:], word * 3 + b"".join(root * 2 + word for root in a.first_roots[1:]))
                if value == 0xffffffffffffffff:
                    self.assertEqual(len(raw), (171, 244, 317)[v - 1])
            self.assertEqual(a.merge(epoch, b).work, 7)
            self.assertEqual(replace(a, work=U256 - 1).merge(epoch, b).preimage(epoch)[112:144],
                             b"\x03" + bytes(31))
            with self.assertRaisesRegex(ValueError, "u64"):
                replace(a, tx_counts=(0xffffffffffffffff,) * v).merge(epoch, b)
        full = 1 << 31
        self.assertEqual(persistent_nodes(full), 0xffffffff)
        self.assertTrue(cache_capacity(full))
        self.assertFalse(cache_capacity(full + 1))
        self.assertEqual(peak_layout(full), (PeakRange(0, full, 0xfffffffe),))
        with self.assertRaisesRegex(ValueError, "capacity"):
            HistoryFrontier(HistoryEpoch(1, 1), full).append(leaf(1, 0))

    def test_original_counts_and_post_block_roots(self):
        proof, sig = bytes(192), bytes(64)
        spend = dict(spends=[_spend(7)], sapling_anchor=bytes(32), spend_proofs=[proof], spend_signatures=[sig])
        output = dict(sapling_outputs=[_sapling_output(12)], output_proofs=[proof])
        spend_only = v6_bytes(**spend, sapling_binding=sig)
        output_only = v6_bytes(**output, sapling_binding=sig)
        mixed = v6_bytes(**spend, **output, sapling_binding=sig,
                         orchard_actions=[_action(1), _action(2)], ironwood_actions=[_action(3)] * 3)
        header = source_header()
        # Compact target 2, work floor(2^256 / 3), and nonzero original solution.
        header = header[:104] + bytes.fromhex("02000003") + header[108:]
        raw = header + b"\x05" + legacy_v1(0) + spend_only + output_only + mixed * 2
        epoch = HistoryEpoch(3, 0x37a5165b)
        roots = (bytes(range(32)), bytes([2]) * 32, bytes([3]) * 32)
        src = history_source(raw)
        self.assertEqual(src.tx_counts, (4, 2, 2))
        self.assertEqual(src.action_counts, (4, 6))
        node = history_leaf(raw, 42, roots, epoch)
        self.assertEqual(node.commitment, sha256(sha256(header).digest()).digest())
        self.assertEqual(node.first_header, header[100:108])
        self.assertEqual(node.work, U256 // 3)
        changed_header = bytearray(raw)
        changed_header[100] ^= 1
        changed = history_leaf(bytes(changed_header), 42, roots, epoch)
        self.assertNotEqual(changed.commitment, node.commitment)
        self.assertNotEqual(changed.first_header, node.first_header)
        self.assertEqual(changed.tx_counts, node.tx_counts)
        self.assertEqual(node.first_roots, roots)
        self.assertNotEqual(node.preimage(epoch), src.leaf(42, (roots[0], roots[2], roots[1]), epoch).preimage(epoch))
        inactive = history_leaf(header + b"\x01" + legacy_v1(0), 42, roots, epoch)
        self.assertEqual(inactive.tx_counts, (0, 0, 0))
        self.assertEqual(inactive.preimage(epoch)[-65:], roots[2] * 2 + b"\x00")
        with self.assertRaises(ValueError):
            history_source(raw + b"\x00")

    def test_ordered_metadata_uses_endpoints_not_extrema(self):
        epoch = HistoryEpoch(3, 5)
        frontier = HistoryFrontier(epoch)
        for i, time in enumerate((30, 2, 200, 15)):
            node = leaf(3, i)
            words = time.to_bytes(4, "little") + node.first_header[4:]
            frontier = frontier.append(replace(node, first_header=words, last_header=words))
        wire = frontier.root_node().preimage(epoch)
        self.assertEqual(wire[32:48], bytes.fromhex("1e0000000f0000000010001f0310001f"))
        for k, offset in enumerate((48, 147, 212)):
            self.assertEqual(wire[offset:offset + 64], bytes([80 + 16 * k]) * 32 + bytes([83 + 16 * k]) * 32)

    def test_v1_v2_original_bundles(self):
        header = source_header()
        header = header[:104] + bytes.fromhex("02000003") + header[108:]
        # V4's in-place Sapling spend, absent outputs and JoinSplits.
        v4 = bytes.fromhex("0400008085202f89") + bytes(18) + b"\x01" + bytes(384) + bytes(66)
        # ZIP 225 prefix and one Sapling output plus two Orchard actions.
        v5 = (bytes.fromhex("050000800a27a726") + bytes(12) + b"\x00\x00\x00\x01"
              + _sapling_output(12) + bytes(8 + 192 + 64)
              + b"\x02" + _action(1) + _action(2) + bytes(1 + 8 + 32 + 1 + 64 * 3))
        sapling, orchard = bytes([7]) * 32, bytes([9]) * 32
        self.assertEqual(history_leaf(header + b"\x01" + v4, 42, (sapling,), HistoryEpoch(1, 1)).tx_counts, (1,))
        raw = header + b"\x02" + v4 + v5
        self.assertEqual(history_source(raw).action_counts, (2, 0))
        self.assertEqual(history_leaf(raw, 42, (sapling, orchard), HistoryEpoch(2, 2)).tx_counts, (2, 1))
        with self.assertRaisesRegex(ValueError, "absent"):
            history_leaf(raw, 42, (sapling,), HistoryEpoch(1, 1))


if __name__ == "__main__":
    unittest.main()
