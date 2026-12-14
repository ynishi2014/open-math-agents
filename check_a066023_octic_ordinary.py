#!/usr/bin/env python3
"""Check the mod-three genus obstruction for the eight-parameter octic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

from flint import (fmpz_mod_poly_ctx, fmpz_mpoly_ctx, fmpz_poly, fq_default_ctx,
                   fq_default_poly_ctx, nmod_mpoly_ctx, nmod_poly)


def odd_part_degree(discriminant):
    coefficients = discriminant.to_dict()
    assert all(j == 0 for i, j in coefficients)
    polynomial = nmod_poly(
        [coefficients.get((i, 0), 0) for i in range(discriminant.degrees()[0] + 1)], 3
    )
    return sum(factor.degree() for factor, order in polynomial.factor_squarefree()[1]
               if order % 2)


def resultant_at_generator(f, g, field):
    """Compute a univariate resultant by Euclidean division in an extension field."""
    value = field.one()
    while g.degree() > 0:
        m, n = f.degree(), g.degree()
        remainder = f % g
        if remainder.is_zero():
            return field.zero()
        if (m*n) % 2:
            value = -value
        value *= g.leading_coefficient() ** (m-remainder.degree())
        f, g = g, remainder
    return value * g[0] ** f.degree()


def check_reductions():
    ring = nmod_mpoly_ctx.get(("x", "y"), 3)
    x, y = ring.gens()
    phi = sum(x**i for i in range(7))
    product_of_branches = y * (y-1) * (y-1-x) * (y-1-x-x*x)
    quartic = product_of_branches + phi * (pow(8, -1, 3)*y + pow(64, -1, 3)*x*x)
    # The discriminant has input degree at most 112, so a single evaluation
    # at an element of degree 113 determines every coefficient.
    z = fmpz_mod_poly_ctx(3)([0, 1])
    field = fq_default_ctx(modulus=z**113 + 2*z**19 + 1)
    poly_ring = fq_default_poly_ctx(field)
    v, t = poly_ring.gen(), poly_ring(field.gen())
    phi_at_t = sum(t**i for i in range(7))
    quartic_at_t = v*(v-1)*(v-1-t)*(v-1-t-t*t) + phi_at_t*(2*v+t*t)
    octic_degrees = Counter()
    quartic_degrees = []
    for a0, a1 in product(range(3), repeat=2):
        shifted = quartic + phi*(a0 + a1*x)
        square_at_t = (quartic_at_t + phi_at_t*(a0+a1*t))**2
        quartic_degrees.append(odd_part_degree(shifted.resultant(shifted.derivative("y"), "y")))
        for b0, b1, b2, b3, c0, c1 in product(range(3), repeat=6):
            rhs = b0 + b1*x + b2*x**2 + b3*x**3 + (c0 + c1*x)*y
            octic = shifted**2 - phi**2*rhs
            discriminant = octic.resultant(octic.derivative("y"), "y")
            rhs_at_t = b0+t*(b1+t*(b2+t*b3)) + (c0+t*c1)*v
            octic_at_t = square_at_t - phi_at_t**2 * rhs_at_t
            independent = resultant_at_generator(octic_at_t, octic_at_t.derivative(), field)
            recovered = {(i, 0): int(value) for i, value in enumerate(independent.polynomial().coeffs())
                         if value}
            assert recovered == discriminant.to_dict()
            if not discriminant:
                assert not rhs
                octic_degrees[0] += 1
            else:
                assert rhs
                octic_degrees[odd_part_degree(discriminant)] += 1
    assert quartic_degrees == [15, 17, 17, 21, 9, 21, 21, 19, 19]
    assert octic_degrees[0] == 9 and sum(octic_degrees.values()) == 3**8
    minimum = min(degree for degree in octic_degrees if degree)
    assert minimum == 22
    return minimum, quartic_degrees


def check_newton_slopes():
    # (degree in the scaled ordinate, order at an input root of Phi_7)
    leading = (8, 0)
    choices = ((4, 1), (1, 2), (0, 2))
    for length in range(1, 4):
        for subset in combinations(choices, length):
            terms = (leading, *subset)
            slopes = set()
            for (i, a), (j, b) in combinations(terms, 2):
                value = Fraction(b-a, i-j)
                if a+i*value == min(order+k*value for k, order in terms):
                    slopes.add(value)
            if (0, 2) in subset:
                expected = {Fraction(1, 4)}
            elif length == 2:
                expected = {Fraction(1, 4), Fraction(1, 3)}
            elif subset == ((1, 2),):
                expected = {Fraction(2, 7)}
            else:
                expected = {Fraction(1, 4)}
            assert slopes == expected


def check_pell_cubics():
    """Necessary conditions on the real cubic coordinate of a primitive fiber point."""
    ring = fmpz_mpoly_ctx.get(("v", "z"))
    v, z = ring.gens()
    surviving = []
    for a in range(1, 13):
        for b in range(3*a):
            for c in range(1-3*a, 3*a):
                for d in range(1-a, a):
                    if not d or (not b and d < 0) or gcd(a, b, c, d) != 1:
                        continue
                    plus, minus = a+b+c+d, -a+b-c+d
                    if plus <= 0 or minus >= 0 or 3*a-2*b+c <= 0 or 3*a+2*b+c <= 0:
                        continue
                    disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
                    if disc <= 0 or disc % 49 or isqrt(disc)**2 != disc:
                        continue
                    if len(fmpz_poly([d, c, b, a]).factor()[1]) != 1:
                        continue
                    r = -plus*minus
                    poly = (a*v**3+b*v**2+c*v+d).resultant(z**2-r*(1-v**2), "v")
                    norm = fmpz_poly([poly[(0, i)] for i in range(7)])
                    degrees = tuple(sorted(f.degree() for f, _ in norm.factor()[1]))
                    assert degrees == (6,) or isqrt(7*r)**2 == 7*r
                    surviving.append((a, b, c, d, r, degrees))
    assert surviving == [(7, 7, 0, -1, 13, (6,)), (8, 4, -4, -1, 7, (3, 3)),
                         (11, 3, -8, -3, 9, (6,)), (12, 9, -3, -2, 32, (6,))]
    boundary = (v**3+v**2-2*v-1).resultant((1+v**2)*z-(1-v**2), "v")
    assert boundary == 13*z**3+z**2-5*z-1


if __name__ == "__main__":
    check_newton_slopes()
    check_pell_cubics()
    minimum, quartics = check_reductions()
    print(f"6552 separable octics have odd-part degree at least {minimum}.")
    print(f"9 square reductions have quartic odd-part degrees {quartics}.")
    print("All 7 nonintegral Newton polygons checked.")
    print("Pell cubic test checked through leading coefficient 12 and at the boundary 13.")
