#!/usr/bin/env python3
"""Check the finite discriminant and linear contact calculations on a Pell conic."""

from collections import Counter
from functools import cache
from math import comb, isqrt

from flint import fmpq, fmpq_mat, fmpq_poly, nmod_mpoly_ctx, nmod_poly


def discriminants_modulo_three():
    ring = nmod_mpoly_ctx.get(("z", "y"), 3)
    z, y = ring.gens()
    phi = sum(z**j for j in range(7))
    template = y * (y - 1) * (y - 1 - z) * (y - 1 - z - z**2)
    degrees = []
    for b in range(3):
        row = []
        for c in range(3):
            polynomial = template + phi * (2*y + z**2 + b*z + c)
            discriminant = polynomial.resultant(polynomial.derivative("y"), "y")
            assert discriminant.degrees()[1] == 0
            coefficients = discriminant.to_dict()
            d = nmod_poly([coefficients.get((j, 0), 0)
                           for j in range(discriminant.degrees()[0] + 1)], 3)
            row.append(sum(f.degree() for f, multiplicity in d.factor_squarefree()[1]
                           if multiplicity % 2))
        degrees.append(row)
    assert min(min(r) for r in degrees) > 4
    p = nmod_poly([1]*7, 3)
    assert p.gcd(p.derivative()) == 1 and all(p(i) != 0 for i in range(3))
    return degrees


X = fmpq_poly([0, 1])
PHI = sum(X**i for i in range(7))
BRANCHES = (0*X, X**0, 1+X, 1+X+X**2)


@cache
def branch_remainder(label, y_power, x_power, order):
    return (X**x_power * BRANCHES[label]**y_power) % PHI**order


def contact_dimension(counts):
    """Dimension of the affine space satisfying the compulsory contacts, or -1."""
    d = sum(counts)
    mu = fmpq(counts[3], d)
    leading = ((X**2 - 2*mu*X + mu*(2*mu-1))**(d//2)
               - X**(d-counts[3]) * (X-1)**counts[3])
    fixed = {(2*k-6, d-k): leading[d-k] for k in range(3, d+1)}
    unknown = [(i, d-k) for k in range(3, d+1) for i in range(2*k-6)]
    equations = []
    for label, multiplicity in enumerate(counts):
        for h in range(multiplicity-1):
            order = multiplicity-1-h
            length = 6*order

            def column(i, j):
                if j < h:
                    return [0]*length
                rem = branch_remainder(label, j-h, i, order)
                return [comb(j, h)*rem[k] for k in range(length)]

            rhs = [0]*length
            for (i, j), val in fixed.items():
                if val:
                    rhs = [a-val*b for a, b in zip(rhs, column(i, j), strict=True)]
            columns = [column(i, j) for i, j in unknown] + [rhs]
            equations.extend(zip(*columns, strict=True))
    if not equations:
        return len(unknown)
    augmented = fmpq_mat([list(row) for row in equations])
    reduced, rank = augmented.rref()
    for i in range(rank):
        if all(reduced[i, j] == 0 for j in range(len(unknown))):
            assert reduced[i, len(unknown)]
            return -1
    return len(unknown) - rank


def verify_contacts():
    summary = {}
    for degree in (4, 6, 8, 10, 14):
        outcomes = Counter()
        surviving = []
        for c0 in range(1, degree):
            for c1 in range(1, degree-c0):
                for c2 in range(1, degree-c0-c1):
                    c3 = degree-c0-c1-c2
                    radicand = c3*(degree-c3)
                    if isqrt(radicand)**2 == radicand:
                        continue
                    counts = (c0, c1, c2, c3)
                    dim = contact_dimension(counts)
                    outcomes[dim] += 1
                    if dim >= 0:
                        surviving.append(counts)
        summary[degree] = dict(sorted(outcomes.items()))
        assert surviving == ({4: [(1, 1, 1, 1)], 8: [(2, 2, 2, 2)]}
                             .get(degree, []))
    assert summary[14] == {-1: 271}
    return summary


if __name__ == "__main__":
    print("Quartic odd-part degrees over F3:", discriminants_modulo_three())
    print("Contact dimensions by cover degree:", verify_contacts())
