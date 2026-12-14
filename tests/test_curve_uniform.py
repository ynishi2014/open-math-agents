"""Independent checks for the one-pole degree audit."""

from fractions import Fraction
from math import comb
from unittest import TestCase

from flint import nmod_poly

from check_a066023_curve_uniform import (
    X, budget, dickson, exclude, inputs, moment_examples, small_part_degree,
)


class CurveUniformTests(TestCase):
    def test_first_degree_losing_anchor_derivative_and_precision(self):
        self.assertEqual(budget(9)[:7], (1, 33, 2, 8, 26, 23, 3))
        self.assertEqual(budget(10)[:7], (0, 40, 1, 9, 29, 25, 4))
        self.assertEqual(budget(6)[0], 4)
        with self.assertRaises(ValueError):
            budget(5)

    def test_nine_zeros_do_not_force_derivative_to_vanish(self):
        x = nmod_poly([0, 1], 7)
        q = 5*x**10 - 2*x**4
        self.assertEqual(q.derivative(), x**3*(x**6-1))
        self.assertFalse(q.derivative().is_zero())

    def test_quadratic_labels_survive_two_moments_after_affine_shifts(self):
        histogram = moment_examples()
        self.assertEqual((sum(histogram), histogram[0]), (301, 1))
        for a in range(7):
            for b in range(7):
                labels = [(x*(x-1)+a*x+b) % 7 for x in range(7)]
                self.assertEqual([sum(comb(t, j) for t in labels) % 7
                                  for j in (1, 2, 3)], [0, 0, 1])

    def test_dickson_seventh_and_zeroth(self):
        self.assertEqual(dickson(0, 3), 2)
        self.assertEqual(dickson(7, 3), 843)
        self.assertEqual(dickson(14, X), dickson(7, X**2-2))

    def test_repeated_factors_and_constants(self):
        x = nmod_poly([0, 1], 29)
        f = (x-1)**4 * (x**2-2)**2
        self.assertEqual(small_part_degree(f, 1), 4)
        self.assertEqual(small_part_degree(f, 2), 8)
        self.assertEqual(small_part_degree(x**0, 2), 0)
        with self.assertRaises(ValueError):
            small_part_degree(x-x, 1)

    def test_inconclusive_prime_and_bad_reduction_do_not_exclude(self):
        for m in (1, 2):
            self.assertIsNone(exclude(X**12-1, 1, m, (29,)))
            self.assertIsNone(exclude(29*X**12-1, 1, m, (29,)))
            self.assertIsNone(exclude(X**12-1, 29, m, (29,)))

    def test_every_obstruction_by_full_factorization(self):
        # Check even duplicate inputs, using direct factorization instead of
        # extracting the small part by Frobenius gcds.
        keys = set()
        for _, num, den in inputs():
            g = tuple(Fraction(int(c), den) for c in num)
            for m in range(1, num.degree()//6 + 1):
                result = exclude(num, den, m)
                self.assertIsNotNone(result)
                p, y, amount = result
                self.assertIn(p, (29, 43, 71))
                self.assertNotEqual(y, 1)
                self.assertEqual(pow(y, 7, p), 1)
                self.assertNotEqual(den % p, 0)
                f = nmod_poly(list(num + den*(1-y)), p)
                self.assertEqual(f.degree(), num.degree())
                observed = sum(t.degree()*e for t, e in f.factor()[1]
                               if t.degree() <= m)
                self.assertEqual(observed, amount)
                self.assertLess(observed, 4*m)
                keys.add((g, m))
        self.assertEqual(len(keys), 117732)
        self.assertEqual(sum(m == 1 for _, m in keys), 59877)

