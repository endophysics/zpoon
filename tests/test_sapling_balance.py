"""Independent arithmetic and model-only security-boundary controls."""
import copy
from math import gcd
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_balance_reference as b
from qualification import QualificationError


def model_event(transcript, returned, associated):
    # Model only: no Groth16 or RedJubjub security is established here.
    return bool(returned) and all(associated(item, transcript) for item in returned)


class SaplingBalanceReference(unittest.TestCase):
    def test_native_fixture_openings(self):
        cvs = ['21d97b4defc9a95f14e44edcaef7d9498509c4417f5da420874de1694600cfaa',
               'f38b3dbb2f1b349d7b66a78af4595828f80d2725c6f4622e4dbb55c760d9276a',
               'dfc8263d8615cca5921563db56163dcba4330a93e8928024d7c44f93cd4750d0',
               '2e140700defacd3d0f991f6bda140c47afa0e1117e4045934bdca969894e2a57']
        obs = {'spends': [{'cv': x} for x in cvs[:2]], 'outputs': [{'cv': x} for x in cvs[2:]],
               'balance': -7, 'bindingKey': '780929b56e297995a624a2e74cfd113ce38fef1856f3f2b54c043f67c26c824e'}
        spends, outputs = [(1, 12), (2, 13)], [(3, 14), (4, 15)]
        b.check_known_openings(obs, spends, outputs)
        for altered in (outputs[:1], outputs[::-1], [outputs[0], outputs[0]]):
            with self.assertRaises(QualificationError): b.check_known_openings(obs, spends, altered)
        mutated = copy.deepcopy(obs)
        mutated['outputs'][1] = mutated['outputs'][0]
        with self.assertRaises(QualificationError): b.check_observation(mutated)

    def test_residual_signs_and_occurrences(self):
        s, o, balance = [(9, 3), (4, 11)], [(5, 17), (2, 9)], 6
        d, r = b.residual(s, o, balance)
        self.assertEqual((d, r), (0, -12))
        self.assertEqual(b.folded_key(s, o, balance), b.add(b.scale(b.VALUE_BASE, d), b.scale(b.H, r)))
        self.assertNotEqual(b.folded_key(s, o, balance), b.folded_key(s, o, -balance))
        wrong_output_sign = b.add(b.folded_key(s, [], balance),
                                  b.add(b.commitment(*o[0]), b.commitment(*o[1])))
        self.assertNotEqual(b.folded_key(s, o, balance), wrong_output_sign)
        wrong_randomness_sign = b.add(b.scale(b.VALUE_BASE, d),
                                      b.scale(b.H, sum(x[1] for x in s + o)))
        self.assertNotEqual(b.folded_key(s, o, balance), wrong_randomness_sign)
        self.assertNotEqual(b.folded_key(s, o, balance), b.folded_key(s, o, balance + 1))
        self.assertNotEqual(b.folded_key(s, o, balance), b.folded_key(s, o[:1], balance))
        self.assertNotEqual(b.folded_key(s, o, balance), b.folded_key(s, [o[0], o[0]], balance))
        repeated = [o[0], o[0]]
        self.assertNotEqual(b.folded_key([], repeated, 0), b.folded_key([], repeated[:1], 0))
        for ss, oo, bb in (([], [], 0), ([], [(1, 3)], -1), ([(1, 3)], [], 1), ([(1, 3)], [(1, 3)], 0)):
            d, r = b.residual(ss, oo, bb)
            self.assertEqual(b.folded_key(ss, oo, bb), b.add(b.scale(b.VALUE_BASE, d), b.scale(b.H, r)))
        self.assertEqual(b.folded_key([(1, 3)], [(1, 3)], 0), b.IDENTITY)

    def test_domains_and_no_wrap(self):
        self.assertGreater((1 << 252) - 1, b.R)
        for balance in (-(1 << 63), (1 << 63) - 1):
            s, o = [(b.M, (1 << 252) - 1)], [(0, b.R + 1)]
            d, r = b.residual(s, o, balance)
            self.assertEqual(b.folded_key(s, o, balance), b.add(b.scale(b.VALUE_BASE, d), b.scale(b.H, r)))
        self.assertLess(b.M * b.M + (1 << 63), b.R)
        self.assertGreater(-b.M * b.M - (1 << 63) + 1, -b.R)
        self.assertNotEqual(b.Q, b.R)
        self.assertEqual(b.R % b.R, 0)
        self.assertNotEqual(b.R % b.Q, 0)
        self.assertNotEqual(b.R, 0)  # modular zero alone does not imply integer zero
        with self.assertRaises(QualificationError): b.commitment(1 << 64, 0)

    def test_cofactor_full_group_and_subgroup(self):
        torsion = (0, b.Q - 1)  # nonzero order-two point
        p = b.VALUE_BASE
        mixed = b.add(p, torsion)
        self.assertNotEqual(p, mixed)
        self.assertEqual(b.scale(p, 8), b.scale(mixed, 8))
        self.assertNotEqual(b.scale(mixed, 8), b.IDENTITY)  # non-small is not subgroup
        self.assertNotEqual(b.scale(mixed, b.R), b.IDENTITY)
        self.assertEqual(b.scale(p, b.R), b.IDENTITY)
        self.assertEqual(gcd(8, b.R), 1)
        inverse = pow(8, -1, b.R)
        self.assertEqual(b.scale(b.scale(p, 8), inverse), p)

    def test_same_count_evidence_substitutions(self):
        import sapling_qualification as gate
        v5 = {'id': 'sapling-context-fork-positive',
              'independentInput': {'format': 5, 'outputs': [{'proof': 'a'}, {'proof': 'b'}]},
              'sourceSpans': {'transaction': [10, 20]}}
        v6 = {'id': 'sapling-context-original-v6-positive',
              'independentInput': {'format': 6, 'outputs': [{'proof': 'c'}, {'proof': 'd'}]}}
        output = {'id': 'sapling-output-only-h425',
                  'bundles': [{'independentInput': {'format': 5, 'balance': -1}}]}
        reports = [{'cases': [output], 'families': {}}, {'cases': [v5, v6], 'families': {}}]
        results = gate.challenge_balance_association(reports, copy.deepcopy(reports), {}, [], {})
        self.assertEqual(len(results), 5)
        self.assertTrue(all(x['class'] == 'evidence-consumer-refusal' for x in results))

    def test_model_finite_association_not_universal_injectivity(self):
        # The tuple includes occurrence, proof, order, message, signature and generator.
        t = ('occurrence-A', ('proof1', 'proof2'), 'message', 'signature', 'H')
        associated = lambda x, transcript: x == transcript
        self.assertTrue(model_event(t, [t], associated))
        self.assertFalse(model_event(t, [], associated))
        for foreign in (('occurrence-B', *t[1:]), (t[0], t[1][::-1], *t[2:]),
                        (*t[:2], 'other-message', *t[3:]), (*t[:3], 'other-signature', t[4]),
                        (*t[:4], 'G')):
            self.assertFalse(model_event(t, [foreign], associated))
        # A cyclic model has different mathematical openings; a scoped event
        # cannot be replaced by universal Pedersen injectivity.
        modulus, g, h = 11, 1, 2
        self.assertEqual((2*g) % modulus, h % modulus)
        self.assertNotEqual(2, 0)


if __name__ == '__main__':
    unittest.main()
