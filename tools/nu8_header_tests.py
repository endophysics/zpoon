#!/usr/bin/env python3
import json
from pathlib import Path
import unittest

from nu8_header_provider import handle, verify


class HeaderProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        profile = json.loads((Path(__file__).resolve().parents[1] / 'profiles/configured-regtest-nu7.json').read_text())
        raw = bytes.fromhex(profile['consensus']['genesis']['rawHex'])
        cls.header = raw[:1487]

    def test_genuine_genesis_and_mutations(self):
        self.assertTrue(verify(self.header, 200, 9))
        for offset in (0, 100, 108, 143, 1486):
            altered = bytearray(self.header)
            altered[offset] ^= 1
            self.assertFalse(verify(bytes(altered), 200, 9), offset)
        self.assertFalse(verify(self.header[:-1], 200, 9))
        self.assertFalse(verify(self.header + b'\x00', 200, 9))
        self.assertFalse(verify(self.header[:140] + b'\xfe\x40\x05\x00\x00' + self.header[143:], 200, 9))

    def test_transport_distinguishes_invalid_and_unsupported(self):
        request = {'job': 7, 'raw': self.header.hex(), 'n': 200, 'k': 9}
        self.assertEqual(handle(request), {'request': request, 'valid': True})
        bad = {**request, 'raw': self.header[:-1].hex()}
        self.assertEqual(handle(bad), {'request': bad, 'valid': False})
        unsupported = {**request, 'n': 96}
        self.assertIn('error', handle(unsupported))


if __name__ == '__main__':
    unittest.main()
