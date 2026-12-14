"""Independent finite checks for the Vojta application. No Lean invocation."""
from math import comb, prod
import unittest

import check_a066023_three_block_vojta as v


class VojtaConstantsTests(unittest.TestCase):
    def test_exceptional_bound_at_zero_and_rounding(self):
        self.assertEqual(v.cutoff_log(0), 2**18)
        self.assertEqual(v.cutoff_log(1), 2**21)
        self.assertEqual(v.cutoff_log(3), 48*2**18)
        self.assertEqual(v.cutoff_log(4), 100*2**18)
        for wrong in (-1, 0.25, True):
            with self.assertRaises(ValueError):
                v.cutoff_log(wrong)

    def test_reduced_cubic_when_no_reduction_is_needed(self):
        # t(t-1)(t-1+x-x^2+x^3)
        self.assertEqual(v.reduced_product((0, 1, 4)), {
            (0, 3): 1, (0, 2): -2, (0, 1): 1, (1, 2): 1, (1, 1): -1,
            (2, 2): -1, (2, 1): 1, (3, 2): 1, (3, 1): -1,
        })
        with self.assertRaises(ValueError):
            v.reduced_product((0, 1, 2))

    def test_all_centres_by_independent_cyclotomic_reduction(self):
        # In z=-X first reduce z^7=1, then replace z^6 by -1-...-z^5.
        for labels in v.LABELS:
            coeff = [[0]*7 for _ in range(4)]
            coeff[0][0] = 1
            for i in labels:
                coeff = [[(coeff[b-1][j] if b else 0)
                          -sum(coeff[b][(j-k) % 7] for k in range(i))
                          for j in range(7)] for b in range(4)]
            expected = {(j, b): (-1)**j*(row[j]-row[6])
                        for b, row in enumerate(coeff)
                        for j in range(6) if row[j] != row[6]}
            self.assertEqual(v.reduced_product(labels), expected)

    def test_exact_maxima_and_coverage(self):
        self.assertEqual(len(v.LABELS), comb(7, 3)-comb(4, 3))
        sizes = [v.check_charts(labels) for labels in v.LABELS]
        self.assertEqual(tuple(map(max, zip(*sizes))), (7, 9, 53))
        v.check_plane()

    def test_f_chart_integrality_for_three_separate_residues(self):
        # F(6)=7*29*197. The CRT point is outside the H1 output interval.
        x, t = 6, 27986
        self.assertEqual(v.value(v.F, x, 0), 39991)
        self.assertEqual(39991, prod((7, 29, 197)))
        self.assertEqual(v.value(v.reduced_product((0, 1, 4)), x, t) % 39991, 0)
        self.assertNotEqual(v.value(v.reduced_product((0, 1, 4)), x, 2) % 39991, 0)

    def test_modulus_includes_fibre_infinity(self):
        bounds = v.check_modulus()
        self.assertEqual(len(bounds), 5)
        self.assertEqual(max(max(row) for row in bounds.values()), 22)
        self.assertGreaterEqual(v.MODULUS_POWER, 22)

    def test_tower_constants_and_small_comparison(self):
        self.assertEqual(v.check_towers(), (590490000000000000000, 200000000000000000000))
        for e in (1, 2, 3, 8, 9, 1024):
            self.assertGreater(v.cutoff_log(e), 2**17*e*e*(1+e.bit_length())+18*e*e)
            self.assertGreater(v.cutoff_log(e), 2*e+9*32*e*e.bit_length()+2)


if __name__ == "__main__":
    unittest.main()
