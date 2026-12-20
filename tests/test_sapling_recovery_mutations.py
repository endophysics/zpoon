import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_recovery_mutations as mutations


class SaplingMutationObservationTests(unittest.TestCase):
    def test_later_guard_requires_unaffected_controls(self):
        target = {13: 'ok'}
        actual = mutations.EXPECTED.copy()
        actual[13] = 'ok'
        self.assertTrue(mutations.observations_match('skip-commitment', target, actual))
        actual[0] = 'authenticationFailure'
        self.assertFalse(mutations.observations_match('skip-commitment', target, actual))

    def test_coupled_ock_requires_all_authentication_failures(self):
        target = {0: 'authenticationFailure'}
        actual = ['authenticationFailure'] * 15
        self.assertTrue(mutations.observations_match('coupled-ock-preimage', target, actual))
        actual[-1] = 'ephemeralKeyMismatch'
        self.assertFalse(mutations.observations_match('coupled-ock-preimage', target, actual))
        self.assertFalse(mutations.observations_match('coupled-ock-preimage', target, actual[:-1]))

    def test_agreement_does_not_constrain_later_failures(self):
        target = {0: 'outgoingPoint'}
        actual = mutations.EXPECTED.copy()
        actual[0] = 'outgoingPoint'
        actual[7:] = ['outgoingPoint'] * 8
        self.assertTrue(mutations.observations_match('agreement-without-cofactor', target, actual))
        actual[4] = 'outgoingPoint'
        self.assertFalse(mutations.observations_match('agreement-without-cofactor', target, actual))


if __name__ == '__main__':
    unittest.main()
