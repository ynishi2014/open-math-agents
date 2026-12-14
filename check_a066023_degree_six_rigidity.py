"""Recompute the two finite-ring interpolation obstructions for input degree six."""

from itertools import combinations, permutations, product
from math import comb, factorial


P = 7
ORDER = 6
ZERO = (0,) * ORDER


def kappa(s):
    """Coefficients of ((1 + pi)**s - 1)/pi in F7[pi]/(pi**6)."""
    return tuple(comb(s, i + 1) % P for i in range(ORDER))


def sum_scaled(terms):
    return tuple(sum(c * value[i] for c, value in terms) % P for i in range(ORDER))


def times(left, right):
    return tuple(sum(left[j] * right[i - j] for j in range(i + 1)) % P
                 for i in range(ORDER))


def six_residues(d):
    # Fourier inversion at the six nonzero elements of F7.
    coefficients = [
        sum_scaled([(pow(6, -1, P) * pow(pow(s, d, P), -j, P), kappa(s))
                    for s in range(1, P)])
        for j in range(ORDER)
    ]
    for s in range(1, P):
        z = pow(s, d, P)
        assert sum_scaled([(pow(z, j, P), c) for j, c in enumerate(coefficients)]) == kappa(s)
    for j in range(1, ORDER):
        ell = d * j % ORDER
        assert coefficients[j][:ell - 1] == (0,) * (ell - 1)
        assert coefficients[j][ell - 1] == pow(factorial(ell), -1, P)

    # Cancel the unit p12. All 7**6 possibilities for p5/p12 are tested.
    targets = [tuple(-x % P for x in coefficients[j - 1]) for j in range(2, ORDER)]
    for q in product(range(P), repeat=ORDER):
        assert any(times(q, coefficients[j]) != targets[j - 2] for j in range(2, ORDER))


def three_residues():
    checked = 0
    for labels in combinations(range(1, P), 3):
        a, b, c = (kappa(s) for s in labels)
        for x, y, z in permutations(range(P), 3):
            # The three-point divided difference must vanish for an affine polynomial.
            determinant = sum_scaled([(y - x, c), (x - z, b), (z - y, a)])
            assert determinant[:2] != ZERO[:2]
            checked += 1
    return checked


if __name__ == "__main__":
    for exponent in (1, -1):
        six_residues(exponent)
    print(f"Six residues: {2 * P**ORDER} possible coefficient ratios excluded.")
    print(f"Three residues: {three_residues()} assignments excluded modulo pi squared.")
