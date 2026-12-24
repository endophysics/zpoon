import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_generated_curated as curated
from observations import canonical_hash


class CuratedInventoryTests(unittest.TestCase):
    def setUp(self):
        self.root = Path('/retained')
        self.files = {}
        for group, names in (('paired', curated.PAIRED), ('controls', curated.CONTROL)):
            for name in names:
                for folder in (('Campaign', 'Proofs/Zebra') if group == 'paired' else ('Campaign',)):
                    path = self.root / folder / (name + '.run.json')
                    self.files[path] = str(path)
        self.files.update({self.root / name: pin for name, pin in curated.PINS.items()})
        self.pins = {}
        for group, names in (('paired', curated.PAIRED), ('controls', curated.CONTROL)):
            self.pins[group] = canonical_hash({name: {
                folder: self.files[self.root / folder / (name + '.run.json')]
                for folder in (('Campaign', 'Proofs/Zebra') if group == 'paired' else ('Campaign',))}
                for name in names})

    def consume(self):
        with patch.object(curated, 'digest', side_effect=self.files.__getitem__), \
             patch.object(curated, 'GROUP_PINS', self.pins):
            return curated._groups(self.root)

    def test_named_receipt_substitution_fails_even_with_same_count(self):
        self.consume()
        first = self.root / 'Campaign/expired.run.json'
        second = self.root / 'Campaign/cold.run.json'
        self.files[first], self.files[second] = self.files[second], self.files[first]
        with self.assertRaisesRegex(ValueError, 'named receipt group: paired'):
            self.consume()

    def test_substituting_control_receipt_fails(self):
        self.consume()
        self.files[self.root / 'Campaign/supplied.run.json'] = self.files[self.root / 'Campaign/fault.run.json']
        with self.assertRaisesRegex(ValueError, 'named receipt group: controls'):
            self.consume()

    def test_pinned_input_substitution_fails(self):
        self.consume()
        self.files[self.root / 'Proofs/expired.json'] = self.files[self.root / 'Proofs/funded.json']
        with self.assertRaisesRegex(ValueError, 'curated input: Proofs/expired.json'):
            self.consume()

    def test_component_boundaries(self):
        result = curated._components()
        self.assertEqual(result['typedCoins']['maturity-before']['result'], 'immature')
        self.assertEqual(result['typedCoins']['wrong-kind']['result'], 'kind')
        self.assertEqual(result['typedCoins']['repeat-across-transactions']['result'], 'missing')
        self.assertEqual(result['fundingEndpoint']['atDeposits'], [0, 0])
        self.assertEqual(result['successorBoundary']['at-stop']['reason'], 'successor')


if __name__ == '__main__':
    unittest.main()
