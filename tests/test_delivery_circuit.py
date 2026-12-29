"""Focused checks of the genuine SDK packet (set ZPOON_SAPLING_CAPTURE)."""

import json
import os
from pathlib import Path, PurePosixPath
import shutil
import sys
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SOURCE / 'tools'))
import delivery_circuit as reader


class SaplingCaptureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = os.environ.get('ZPOON_SAPLING_CAPTURE')
        if path is None:
            raise unittest.SkipTest('set ZPOON_SAPLING_CAPTURE to the scoped SDK packet')
        cls.packet = Path(path).resolve()
        cls.report = reader.check(cls.packet.parent, cls.packet, SOURCE)

    def copy_packet(self, work):
        packet = Path(work).resolve() / 'sdk-capture'
        shutil.copytree(self.packet, packet, copy_function=os.link)
        return packet

    @staticmethod
    def reseal(packet, *names):
        changed = {name: reader.sha(packet / name) for name in names}
        sums = packet / 'SHA256SUMS'
        lines = [line.split('  ', 1) for line in sums.read_text(encoding='ascii').splitlines()]
        sums.unlink()
        sums.write_text(''.join(f'{changed.get(name, digest)}  {name}\n' for digest, name in lines),
                        encoding='ascii')

    def test_resealed_recorder_root_contradictions_are_rejected(self):
        name = 'capture-units.json'
        graph = reader.read_json(self.packet / name)
        index, = graph['roots']
        root = graph['units'][index]
        target = root['target']
        other_source = str(PurePosixPath(target['src_path']).with_name('v6-zebra-observe.rs'))
        bellman, = (dep for dep in root['dependencies'] if dep['extern_crate_name'] == 'bellman')
        bls12_381, = (dep for dep in root['dependencies'] if dep['extern_crate_name'] == 'bls12_381')
        bellman_target = graph['units'][bellman['index']]['target']
        for record, field, replacement, message in (
            (target, 'src_path', other_source, 'capture recorder root source'),
            (target, 'kind', ['lib'], 'capture recorder root build target'),
            (root, 'platform', 'aarch64-unknown-linux-gnu', 'capture recorder root build target'),
            (graph, 'roots', [index, index], 'capture must have one recorder root'),
            (bellman, 'index', bls12_381['index'], 'capture recorder direct dependency: bellman'),
            (bellman_target, 'src_path', str(PurePosixPath(bellman_target['src_path']).with_name('gadgets.rs')),
             'recorder direct SDK source: bellman'),
        ):
            with self.subTest(field=field, expected=message), tempfile.TemporaryDirectory() as work:
                packet = self.copy_packet(work)
                path = packet / name
                original = record[field]
                record[field] = replacement
                path.unlink()
                path.write_text(json.dumps(graph) + '\n', encoding='utf-8')
                record[field] = original
                self.reseal(packet, name)
                with self.assertRaisesRegex(ValueError, message):
                    reader.check(packet.parent, packet, SOURCE)

    def test_resealed_manifest_recorder_path_substitution_is_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            packet = self.copy_packet(work)
            manifest = packet / 'capture-Cargo.toml'
            text = manifest.read_text(encoding='utf-8')
            manifest.unlink()
            manifest.write_text(text.replace('src/bin/sapling-circuit-capture.rs',
                                             'src/bin/v6-zebra-observe.rs', 1), encoding='utf-8')
            receipt = packet / 'SDK.json'
            sdk = reader.read_json(receipt)
            sdk['captureManifestSha256'] = reader.sha(manifest)
            receipt.unlink()
            receipt.write_text(json.dumps(sdk) + '\n', encoding='utf-8')
            self.reseal(packet, manifest.name, receipt.name)
            with self.assertRaisesRegex(ValueError, 'capture manifest recorder binary'):
                reader.check(packet.parent, packet, SOURCE)

    def test_isolated_matrix_controls(self):
        output = self.report['systems']['output']['selectedMatrixControls']
        self.assertEqual(output['cmuPublicShift']['failingRowsWithoutOmission'],
                         {case: [7826] for case in ('nominal', 'zero', 'max-high')})
        self.assertEqual(output['cmuLinkedShift']['failingRowsWithoutOmission'],
                         {case: [7824] for case in ('nominal', 'zero', 'max-high')})
        spend = self.report['systems']['spend']
        self.assertEqual(spend['selectedMatrixControls']['anchorLinkedShift']['failingRowsWithoutOmission'],
                         {'nominal': [76893], 'zero-waiver': [], 'max-high': [76893]})
        self.assertEqual(spend['localNonStrictDecomposition']['rangeControlFailingRows'], [32672])

    def test_relabel_only_preserves_both_systems(self):
        with tempfile.TemporaryDirectory() as work:
            packet = self.copy_packet(work)
            for kind in reader.SHAPES:
                path = packet / f'{kind}.names.tsv'
                labels = path.read_text(encoding='utf-8').splitlines()
                path.unlink()
                with path.open('w', encoding='utf-8') as out:
                    for i, line in enumerate(labels):
                        slot, index, _ = line.split('\t', 2)
                        out.write(f'{slot}\t{index}\trelabel-{i}\n')
            # Relabeling changes retained bytes, but not any semantic check.
            with self.assertRaisesRegex(ValueError, r'packet SHA-256: .*\.names\.tsv'):
                reader.check_hashes(packet)
            self.reseal(packet, *(f'{kind}.names.tsv' for kind in reader.SHAPES))
            self.assertEqual(reader.check(packet.parent, packet, SOURCE), self.report)

    def test_malformed_projection_has_no_diagnostic_fallback(self):
        kind = 'output'
        _, inputs, aux, rows, _ = reader.SHAPES[kind]
        name = f'{kind}.projection.tsv'
        projection = (self.packet / name).read_text(encoding='ascii')
        with tempfile.TemporaryDirectory() as work:
            packet = Path(work)
            for replacement, message in [('', 'projection width'), ('value_bits\trow\t0\n', 'projection slot')]:
                with self.subTest(message=message):
                    (packet / name).write_text(projection.replace('value_bits\taux\t0\n', replacement, 1),
                                               encoding='ascii')
                    with self.assertRaisesRegex(ValueError, message):
                        reader.project(packet, kind, {'input': inputs, 'aux': aux, 'row': rows})

    def test_changed_density_coefficient_is_not_a_literal_match(self):
        kind = 'output'
        with tempfile.TemporaryDirectory() as work:
            packet = Path(work)
            for path in self.packet.glob(f'{kind}*'):
                if path.name != f'{kind}.r1cs':
                    os.link(path, packet / path.name)
            path = self.packet / f'{kind}.r1cs'
            matrix = bytearray(path.read_bytes())
            # Last field coefficient followed by the two empty column counts.
            matrix[-(32 + 2 * reader.COUNT.size)] = 2
            (packet / path.name).write_bytes(matrix)
            with self.assertRaisesRegex(ValueError, r'literal term at row 7832, column 0, term 0'):
                reader.check_shape(packet, kind)


if __name__ == '__main__':
    unittest.main()
