"""Finite checks for the two applications to all inputs of A066023."""
from math import gcd
import unittest

import check_a066023_vojta_density as v


class VojtaDensityTests(unittest.TestCase):
    def test_empty_support_and_prime_powers(self):
        self.assertEqual(v.prime_support(1), set())
        self.assertEqual(v.prime_support(2**9*7**2), {2, 7})
        with self.assertRaises(ValueError):
            v.prime_support(0)

    def test_shared_primes_count_once_at_first_endpoint(self):
        # 129=3*43 and 8^7+1=3*43*5419. Both coordinates are even.
        self.assertEqual(v.six_lines(2, 8), (2*3*43*5419, 2**28))
        self.assertEqual(v.blowup(2, 8), (129, 2**21))

    def test_repeated_seven_at_bad_reduction(self):
        self.assertEqual(6**7+1, 7**2*29*197)
        radical, _ = v.six_lines(6, 216)
        self.assertEqual(gcd(radical, 7**2), 7)
        self.assertEqual(v.blowup(6, 216), (6**7+1, 216**7))

    def test_divisibility_needed_to_drop_input_factor(self):
        # For n=2,m=3 we must retain the prime 43.
        self.assertEqual(v.six_lines(2, 3), (2*3*43*547, 6**7))
        self.assertEqual(v.blowup(2, 3), (1, 129*3**7))

    def test_two_general_formulas_on_small_points(self):
        for n in range(2, 12):
            for m in range(n+1, 19):
                g = gcd(n**7+1, m**7+1)
                self.assertEqual(v.blowup(n, m), (g, (n**7+1)*m**7//g))
                hits, height = v.six_lines(n, m)
                support = v.prime_support(n*m*(n**7+1)*(m**7+1))
                self.assertEqual(v.prime_support(hits), support)
                self.assertEqual(height, (n*m)**7)

    def test_height_inequalities_at_known_solutions(self):
        self.assertEqual(v.check_examples(), 10)

    def test_invalid_points_are_rejected(self):
        for f in (v.six_lines, v.blowup):
            for pair in ((1, 2), (2, 2), (3, 2), (2.0, 3)):
                with self.assertRaises(ValueError):
                    f(*pair)


if __name__ == "__main__":
    unittest.main()
