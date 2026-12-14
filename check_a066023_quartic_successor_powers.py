#!/usr/bin/env python3
"""Verify the finite-field tests for the quartic over B with x = 1 - B^k."""

from functools import cache
from itertools import product

from flint import nmod_mpoly_ctx, nmod_poly


# Each pair (p, h) ranges over every A(B) of degree less than 2h.
MINIMUM_ODD_DEGREES = {
    3: {1: 9, 2: 18, 4: 36, 5: 45, 7: 63},
    5: {1: 18, 2: 36, 3: 54},
    11: {1: 16},
    13: {1: 18},
    17: {1: 18},
    19: {1: 20},
}


def check_cyclotomic_units(prime):
    """Check valuation one at every primitive seventh root, including split primes."""
    order = next(i for i in range(1, 7) if pow(prime, i, 7) == 1)
    x = nmod_poly([0, 1], prime**2)
    phi = sum(x**i for i in range(7))
    remainder = pow(1 - x, prime**order - 1, phi) - 1
    coefficients = [int(remainder[i]) for i in range(6)]
    assert all(c % prime == 0 for c in coefficients)
    quotient = nmod_poly([c // prime for c in coefficients], prime)
    assert quotient.gcd(nmod_poly([1] * 7, prime)) == 1


def quartic(x, a, y, prime):
    phi = sum(x**i for i in range(7))
    template = y * (y - 1) * (y - 1 - x) * (y - 1 - x - x**2)
    return template + phi * (pow(8, -1, prime) * y + pow(64, -1, prime) * x**2 + a)


@cache
def discriminant_coefficients(prime):
    ring = nmod_mpoly_ctx.get(("x", "a", "y"), prime)
    x, a, y = ring.gens()
    polynomial = quartic(x, a, y, prime)
    delta = polynomial.resultant(polynomial.derivative("y"), "y")
    x_degree, a_degree, y_degree = delta.degrees()
    assert (a_degree, y_degree) == (3, 0)
    terms = delta.to_dict()
    return tuple(nmod_poly([terms.get((i, j, 0), 0) for i in range(x_degree + 1)], prime)
                 for j in range(4))


def check_minimum(prime, exponent, expected):
    b = nmod_poly([0, 1], prime)
    x = 1 - b**exponent
    c0, c1, c2, c3 = (f.compose(x) for f in discriminant_coefficients(prime))
    minimum = None
    count = 0
    for coefficients in product(range(prime), repeat=2 * exponent):
        a = nmod_poly(list(coefficients), prime)
        delta = ((c3 * a + c2) * a + c1) * a + c0
        assert delta
        odd_degree = sum(f.degree() for f, order in delta.factor_squarefree()[1] if order % 2)
        minimum = odd_degree if minimum is None else min(minimum, odd_degree)
        count += 1
    assert count == prime**(2 * exponent) and minimum == expected and minimum > 6
    return count


def check_specialization():
    # A direct elimination after a nonlinear substitution checks both variable orders.
    prime = 3
    ring = nmod_mpoly_ctx.get(("b", "y"), prime)
    b, y = ring.gens()
    x = 1 - b**2
    a = 1 + b + 2 * b**3
    equation = quartic(x, a, y, prime)
    direct = equation.resultant(equation.derivative("y"), "y")
    univariate = nmod_poly([0, 1], prime)
    x1 = 1 - univariate**2
    a1 = 1 + univariate + 2 * univariate**3
    expanded = sum(c.compose(x1) * a1**j
                   for j, c in enumerate(discriminant_coefficients(prime)))
    assert direct.to_dict() == {(i, 0): int(v) for i, v in enumerate(expanded) if v}


def check_sextic_boundary():
    possibilities = []
    for v, w in product(range(7), repeat=2):
        labels = [(s + v + w * pow(s, -1, 7)) % 7 for s in range(1, 7)]
        if all(labels.count(j) == 1 for j in (3, 4, 5, 6)):
            possibilities.append((v, w))
    assert possibilities == [(0, 0), (1, 0), (2, 0)]
    for p in (2, 29):
        check_cyclotomic_units(p)
    targets = {(1 - z) % 29 for z in range(2, 29) if pow(z, 7, 29) == 1}
    counts = [sum(pow(b, g, 29) in targets for b in range(1, 29)) for g in (1, 2, 4)]
    assert counts == [6, 8, 8]


if __name__ == "__main__":
    check_specialization()
    check_sextic_boundary()
    for p, cases in MINIMUM_ODD_DEGREES.items():
        check_cyclotomic_units(p)
        for h, expected_minimum in cases.items():
            tested = check_minimum(p, h, expected_minimum)
            print(f"p={p} h={h} cases={tested} minimum={expected_minimum}", flush=True)
