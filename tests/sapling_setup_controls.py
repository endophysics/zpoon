"""Focused controls using the real selected setup packet, not generated parameters.

Usage: python3 -I -S -B tests/sapling_setup_controls.py PACKET SOURCE
"""

from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import unittest


READER = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'tools/delivery_sapling_setup.py'))

# Independently fixed coordinates in the selected Output files. Full offsets
# keep the controls from sharing the implementation's vector/row locator.
OUTPUT_IC_OFFSET = 868
OUTPUT_A_OFFSET = 1_538_608
OUTPUT_TAIL_OFFSET = 3_540_024
OUTPUT_RECORD_OFFSET = OUTPUT_TAIL_OFFSET + 68
OUTPUT_RECORD_BYTES = 544
OUTPUT_EQUAL_A_ENTRIES = (70, 71)
OUTPUT_B_COEFFICIENT = 241_325  # row 1290, B column, auxiliary wire 1289
G1_BYTES = 96


def swap(data, first, second, width):
    data[first:first + width], data[second:second + width] = data[second:second + width], data[first:first + width]


class HistoricalSetupControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix = (PACKET / 'output.r1cs').read_bytes()
        cls.parameters = (PACKET / 'sapling-output.params').read_bytes()
        cls.key = (PACKET / 'output.vk').read_bytes()

    def semantic(self, matrix=None, parameters=None, key=None):
        return READER['_check_role']('output', self.matrix if matrix is None else matrix,
                                     self.parameters if parameters is None else parameters,
                                     self.key if key is None else key)

    def test_selected_spend_and_output_public_association_checks(self):
        report = READER['check'](PACKET.parent, PACKET, SOURCE)
        roles = report['roles']
        self.assertEqual(report['historicalSetupStatus'], 'partially checked with named residual')
        for kind, a, b, count, tail in [('output', 6298, 4850, 97, 3_540_024),
                                        ('spend', 85390, 61300, 97, 47_905_560)]:
            with self.subTest(kind=kind):
                vectors = roles[kind]['parameters']['vectors']
                self.assertEqual((vectors['A'], vectors['B_G1'], vectors['B_G2']), (a, b, b))
                transcript = roles[kind]['transcript']
                self.assertEqual((transcript['count'], transcript['offset']), (count, tail))
                self.assertTrue(transcript['finalDeltaG1Matches'])
                self.assertGreater(roles[kind]['exactPointComparisons']['A/B_G1 opposite'], 0)

    def admission_copy(self, root, *hosts):
        for host in hosts:
            shutil.copytree(PACKET / 'admission' / host, root / host)
        producer = PACKET / 'admission/producer'
        if producer.is_dir():
            shutil.copytree(producer, root / 'producer')

    def test_one_host_cannot_stand_in_for_both(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            self.admission_copy(root, 'darwin-arm64')
            shutil.copytree(root / 'darwin-arm64', root / 'linux-x86_64')
            with self.assertRaisesRegex(ValueError, 'linux-x86_64 admission platform'):
                READER['_admissions'](root, SOURCE)

    def test_reused_output_run_does_not_establish_spend(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            host = 'darwin-arm64'
            self.admission_copy(root, host)
            shutil.copyfile(root / host / 'output.argv', root / host / 'spend.argv')
            with self.assertRaisesRegex(ValueError, 'selected Spend invocation'):
                READER['_admissions'](root, SOURCE)

    def test_reordered_valid_query_points_fail_algebraic_relation(self):
        # Equal polynomials for primary+aux wires 70 and 71 require the same
        # G1 point. Swapping the second with a different original finite A point
        # preserves all vector lengths, key bytes and transcript checks.
        first, second = (OUTPUT_A_OFFSET + G1_BYTES * i for i in OUTPUT_EQUAL_A_ENTRIES)
        other = OUTPUT_A_OFFSET + G1_BYTES * 1077
        mutated = bytearray(self.parameters)
        self.assertEqual(mutated[first:first + G1_BYTES], mutated[second:second + G1_BYTES])
        self.assertNotEqual(mutated[second:second + G1_BYTES], mutated[other:other + G1_BYTES])
        swap(mutated, second, other, G1_BYTES)
        with self.assertRaisesRegex(ValueError, r'ordered A/A equal query commitments \(wires 70, 71\)'):
            self.semantic(parameters=mutated)

    def test_coefficient_sign_flip_preserves_support_but_requires_other_point(self):
        # In row 1290 this wire has A=-1 and B=1 and no other nonzero A/B
        # entries. Changing the B coefficient to -1 demands equality instead
        # of negation, without changing either nonzero-column count.
        mutated = bytearray(self.matrix)
        pos = OUTPUT_B_COEFFICIENT
        self.assertEqual(mutated[pos:pos + 32], (1).to_bytes(32, 'little'))
        mutated[pos:pos + 32] = (READER['FR'] - 1).to_bytes(32, 'little')
        with self.assertRaisesRegex(ValueError, r'ordered A/B_G1 equal query commitments \(wires 1295, 1295\)'):
            self.semantic(matrix=mutated)
        mutated[pos:pos + 32] = bytes(32)
        with self.assertRaisesRegex(ValueError, 'B_G1 vector length: 4850 != 4849'):
            self.semantic(matrix=mutated)

    def test_density_order_includes_constant_wire(self):
        # Six trailing rows each take 3 little-endian lengths and one 37-byte
        # A term. Swap wire indices of the first two, leaving shapes and the
        # number of active columns unchanged.
        first_index = len(self.matrix) - 6 * 49 + 5
        mutated = bytearray(self.matrix)
        swap(mutated, first_index, first_index + 49, 4)
        with self.assertRaisesRegex(ValueError, 'ordered public density row 7827'):
            self.semantic(matrix=mutated)

    def test_transcript_challenge_and_final_delta_are_distinct_checks(self):
        mutated = bytearray(self.parameters)
        mutated[OUTPUT_RECORD_OFFSET + 480] ^= 1
        with self.assertRaisesRegex(ValueError, 'contribution 0 transcript hash'):
            self.semantic(parameters=mutated)
        mutated[OUTPUT_RECORD_OFFSET + 480] ^= 1
        # The final record's delta_after is not part of its own challenge.
        # An earlier genuine point leaves the entire challenge chain intact.
        final = len(mutated) - OUTPUT_RECORD_BYTES
        earlier = mutated[OUTPUT_RECORD_OFFSET:OUTPUT_RECORD_OFFSET + G1_BYTES]
        self.assertNotEqual(mutated[final:final + G1_BYTES], earlier)
        mutated[final:final + G1_BYTES] = earlier
        with self.assertRaisesRegex(ValueError, 'final contribution deltaG1'):
            self.semantic(parameters=mutated)

    def test_integrity_rejects_replaced_ic_even_when_public_predicates_hold(self):
        # Swapping primary IC points and resealing the exact key prefix is not
        # detected by the partial algebraic checks, and must not be reported as
        # a semantic IC test. The fixed artifact selection still rejects it.
        mutated = bytearray(self.parameters)
        first, second = OUTPUT_IC_OFFSET + G1_BYTES, OUTPUT_IC_OFFSET + 2 * G1_BYTES
        self.assertNotEqual(mutated[first:first + G1_BYTES], mutated[second:second + G1_BYTES])
        swap(mutated, first, second, G1_BYTES)
        mutated_key = mutated[:len(self.key)]
        self.assertTrue(self.semantic(parameters=mutated, key=mutated_key)['key']['exactParameterPrefix'])
        with self.assertRaisesRegex(ValueError, 'exact verifying-key prefix'):
            self.semantic(parameters=mutated)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            for name in READER['AUDITED_FILES']:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(PACKET / name, root / name)
            (root / 'output.r1cs').write_bytes(self.matrix)
            (root / 'sapling-output.params').write_bytes(mutated)
            (root / 'output.vk').write_bytes(mutated_key)
            with self.assertRaisesRegex(ValueError, r'sapling-output\.params selected SHA-256'):
                READER['check'](root, root, SOURCE)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    PACKET, SOURCE = (Path(arg).resolve() for arg in sys.argv[1:])
    unittest.main(argv=[sys.argv[0], '-v'])
