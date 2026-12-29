"""Small exhaustive check in additive Z/p, not an experiment on native signatures."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, perm
import unittest


def admit(prior, draws):
    seen = {0, *prior}
    for z in draws:
        if z in seen:
            return False
        seen.add(z)
    return True


def accepts(order, residuals, draws):
    return sum(z * e for z, e in zip(draws, residuals, strict=True)) % order == 0


class FiniteSampling(unittest.TestCase):
    def test_exact_counts_and_successful_fibers(self):
        # Equal versus strict inclusion of the draw alphabet in Z/p, with
        # empty, singleton, multi-coordinate and exhausted remaining support.
        for p, n, prior, m in ((5, 5, (), 2), (7, 5, (2,), 0), (7, 5, (1, 2), 1),
                               (7, 5, (2,), 3), (5, 5, (1, 2, 3), 2)):
            with self.subTest(order=p, alphabet=n, prior=prior, width=m):
                raw = tuple(product(range(n), repeat=m))
                admitted = {x for x in raw if admit(prior, x)}
                allowed = set(range(1, n)).difference(prior)
                self.assertEqual(len(raw), n ** m)
                self.assertEqual(admitted, set(permutations(allowed, m)))
                self.assertEqual(len(admitted), perm(n - 1 - len(prior), m))
                abort = Fraction(len(raw) - len(admitted), len(raw))
                self.assertLessEqual(abort, Fraction(m * (len(prior) + 1) + comb(m, 2), n))

                # The actual surviving fiber has N-h-m points, not N-1.
                for pivot in range(m):
                    for count in Counter(x[:pivot] + x[pivot + 1:] for x in admitted).values():
                        self.assertEqual(count, n - len(prior) - m)

                for residuals in product(range(p), repeat=m):
                    successful = {x for x in raw if accepts(p, residuals, x)}
                    actual = successful & admitted
                    if not any(residuals):
                        self.assertEqual(actual, admitted)
                        continue
                    for pivot, e in enumerate(residuals):
                        if e:
                            fixed = {x[:pivot] + x[pivot + 1:] for x in successful}
                            self.assertEqual(len(successful), len(fixed))
                    self.assertLessEqual(Fraction(len(actual), len(raw)), Fraction(1, n))
                    if admitted:
                        self.assertLessEqual(Fraction(len(actual), len(admitted)),
                                             Fraction(1, n - len(prior) - m))
                    if m == 1:
                        self.assertFalse(actual)

    def test_independent_nonzero_control_has_wrong_probability(self):
        for p, n in ((5, 5), (7, 5), (7, 7)):
            with self.subTest(order=p, alphabet=n):
                residuals = (1, p - 1)
                wrong_samples = tuple(product(range(1, n), repeat=2))
                actual_samples = [x for x in wrong_samples if admit((), x)]
                wrong = Fraction(sum(accepts(p, residuals, x) for x in wrong_samples), len(wrong_samples))
                actual = Fraction(sum(accepts(p, residuals, x) for x in actual_samples), len(actual_samples))
                # In this small model the equation requires equal draws. Only
                # the false independent nonzero model assigns those mass.
                self.assertEqual(wrong, Fraction(1, n - 1))
                self.assertEqual(actual, 0)


if __name__ == '__main__':
    unittest.main()
