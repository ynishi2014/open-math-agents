#!/usr/bin/env python3
"""Verify the integer-polynomial certificates for the two-prime case of A066023.

Requires python-flint. The accompanying note states the deductions from the
checks, including the six lower-degree pairs and the finite Lean theorem.
"""

import argparse
from fractions import Fraction
from functools import lru_cache
import gzip
from itertools import combinations
import json
from math import comb, gcd, lcm
from pathlib import Path

import flint

LOWER = 5000
LINEAR_ORDER = 4
CYCLOTOMIC_ORDER = 13
WEIGHT = LINEAR_ORDER + 6 * CYCLOTOMIC_ORDER
DEGREE_Y = WEIGHT // 3
TERMS = [(i, j) for i in range(WEIGHT + 1) for j in range((WEIGHT - i) // 3 + 1)]
U = flint.fmpz_poly([0, 1])
PHI = sum((-U) ** j for j in range(7))
RING = flint.fmpz_mpoly_ctx.get(["x", "y"])
X, Y = RING.gens()
NONZERO_FACTORS = (X, X + 1, Y, Y + 1, Y - X, Y + X**2, Y - X**3,
                   sum((-X)**j for j in range(7)))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


@lru_cache(maxsize=None)
def power_residue(kind, order, exponent):
    modulus = PHI if kind == "cyclotomic" else U**7 + 1
    return U**exponent % modulus**order


def interpolation_kernel(labels, pivots):
    """Recover the space of polynomials from exact Taylor conditions."""
    rows = []
    for label in labels:
        for h in range(CYCLOTOMIC_ORDER):
            order = CYCLOTOMIC_ORDER - h
            columns = [
                comb(j, h) * (-1)**((label + 1) * (j - h))
                * power_residue("cyclotomic", order, i + label * (j - h))
                if j >= h else flint.fmpz_poly([]) for i, j in TERMS
            ]
            rows.extend([[p[k] for p in columns] for k in range(6 * order)])
    for h in range(LINEAR_ORDER):
        order = LINEAR_ORDER - h
        columns = [
            comb(i, h) * (-1)**(i - h) * power_residue("linear", order, j)
            if i >= h else flint.fmpz_poly([]) for i, j in TERMS
        ]
        rows.extend([[p[k] for p in columns] for k in range(7 * order)])
    raw, dimension = flint.fmpz_mat(rows).nullspace()
    require(dimension == len(pivots), "unexpected kernel dimension")
    basis = []
    for j in range(dimension):
        row = [int(raw[i, j]) for i in range(len(TERMS))]
        content = gcd(*row)
        basis.append([z // content for z in row])
    restriction = flint.fmpz_mat([[row[i] for i in pivots] for row in basis])
    return (restriction.inv() * flint.fmpz_mat(basis)).numer_denom()


def check_vanishing_orders(polynomial, labels, *, cyclotomic_order=CYCLOTOMIC_ORDER,
                           linear_order=LINEAR_ORDER):
    """Expand after translation and check each monic division in Z[T]."""
    for label in labels:
        translated = polynomial.compose(X, Y - (-X)**label).to_dict()
        for h in range(cyclotomic_order):
            column = {int(i): z for (i, j), z in translated.items() if j == h}
            coefficient = flint.fmpz_poly([column.get(i, 0) for i in range(max(column, default=-1) + 1)])
            require(not coefficient % PHI**(cyclotomic_order - h), "cyclotomic Taylor coefficient")
    translated = polynomial.compose(X - 1, Y).to_dict()
    for h in range(linear_order):
        column = {int(j): z for (i, j), z in translated.items() if i == h}
        coefficient = flint.fmpz_poly([column.get(j, 0) for j in range(max(column, default=-1) + 1)])
        require(not coefficient % (U**7 + 1)**(linear_order - h), "linear Taylor coefficient")


def small_on_cell(coeffs, width, left):
    """Exact Bernstein bound in m/n³ on [left/width,(left+1)/width]."""
    degree = DEGREE_Y
    denominator = lcm(*(comb(degree, k) for k in range(degree + 1))) * width**degree
    # Scaled Bernstein coefficients of ((left+z)/width)^j on 0 ≤ z ≤ 1.
    change = [
        [sum(comb(j, h) * left**(j - h) * comb(k, h)
             * (denominator // (width**j * comb(degree, h)))
             for h in range(min(j, k) + 1)) for k in range(degree + 1)]
        for j in range(degree + 1)
    ]
    powers = [[0] * (degree + 1) for _ in range(WEIGHT + 1)]
    for (i, j), c in coeffs.items():
        powers[i + 3*j][j] = c
    bernstein = flint.fmpz_mat(powers) * flint.fmpz_mat(change)
    bound = sum(Fraction(max(abs(int(z)) for z in row), denominator * LOWER**(WEIGHT - k))
                for k, row in enumerate(bernstein.tolist()))
    return bound < Fraction(LOWER - 1, LOWER)**CYCLOTOMIC_ORDER


def strip_known_factors(polynomial):
    require(bool(polynomial), "zero certificate")
    for factor in NONZERO_FACTORS:
        while True:
            quotient, remainder = divmod(polynomial, factor)
            if remainder:
                break
            polynomial = quotient
    return polynomial


def common_roots(polynomials, prime):
    """Check affine roots modulo p and projective directions at (-1,-1)."""
    require(prime in (2, 3, 5, 11, 13, 17, 19, 23), "unsupported prime")
    points = {(a, b) for a in range(prime) for b in range(prime)}
    directions = [(1, b) for b in range(prime)] + [(0, 1)]
    for polynomial in polynomials:
        coeffs = [(int(i), int(j), int(c) % prime) for (i, j), c in polynomial.to_dict().items()]
        points = {(a, b) for a, b in points
                  if sum(c * pow(a, i, prime) * pow(b, j, prime) for i, j, c in coeffs) % prime == 0}
        shifted = polynomial.compose(X - 1, Y - 1).to_dict()
        order = min(i + j for i, j in shifted)
        initial = [(int(i), int(j), int(c) % prime) for (i, j), c in shifted.items() if i + j == order]
        directions = [(a, b) for a, b in directions
                      if sum(c * pow(a, i, prime) * pow(b, j, prime) for i, j, c in initial) % prime == 0]
    return points <= {(prime - 1, prime - 1)} and not directions


def seven_quotients(polynomial):
    """Taylor coefficients after n=7h-1, m=7k-1, divided by 7^17."""
    scaled, remainder = divmod(polynomial.compose(7 * Y - 1, 7 * X - 1),
                               RING.constant(7**17))
    require(not remainder, "insufficient common power of seven")
    linear = flint.fmpz_poly([0, 1, -21, 245, -1715, 7203, -16807, 16807])
    require(49 * linear == (7 * U - 1)**7 + 1, "incorrect linear polynomial")
    coeffs = scaled.to_dict()
    quotients = []
    for degree in range(int(scaled.degrees()[1]) + 1):
        row = {int(i): z for (i, j), z in coeffs.items() if j == degree}
        coefficient = flint.fmpz_poly([row.get(i, 0) for i in range(max(row, default=-1) + 1)])
        quotient, remainder = divmod(coefficient, linear**max(0, LINEAR_ORDER - degree))
        require(not remainder, "failed divisibility after extracting seven")
        quotients.append(list(map(int, quotient.coeffs())))
    return quotients


def verify_pair(record, shared_seven=False):
    labels = tuple(record["labels"])
    numerator, denominator = interpolation_kernel(labels, record["pivots"])
    intervals = []
    for cell in record["cells"]:
        width, left = cell["h"], cell["k"]
        require(0 <= left < width, "invalid cell")
        intervals.append((Fraction(left, width), Fraction(left + 1, width)))
        projected = flint.fmpz_mat(cell["coordinates"]) * numerator
        coefficients = projected / denominator
        require(coefficients * denominator == projected, "nonintegral polynomial")
        polynomials = []
        for row in coefficients.tolist():
            coeffs = {term: int(z) for term, z in zip(TERMS, row) if z}
            polynomial = RING.from_dict(coeffs)
            check_vanishing_orders(polynomial, labels)
            if shared_seven:
                seven_quotients(polynomial)
            require(small_on_cell(coeffs, width, left), "polynomial exceeds divisibility bound")
            polynomials.append(strip_known_factors(polynomial))
        require(common_roots(polynomials, cell["prime"]), "unresolved common root")
    end = Fraction(0)
    for left, right in sorted(intervals):
        require(left == end, "gap or overlap in interval cover")
        end = right
    require(end == 1, "incomplete interval cover")
    print(f"Verified residues {labels} on {len(intervals)} intervals", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pair", nargs=2, type=int, metavar=("FIRST", "SECOND"))
    parser.add_argument("--shared-seven", action="store_true",
                        help="check the additional case in which seven divides the cyclotomic value")
    args = parser.parse_args()
    filename = "a066023-with-seven.json.gz" if args.shared_seven else "a066023-two-primes.json.gz"
    source = Path(__file__).resolve().parent / "certificates" / filename
    with gzip.open(source, "rt") as file:
        certificate = json.load(file)
    records = certificate["pairs"]
    expected = [pair for pair in combinations(range(7), 2) if pair[1] >= 4]
    require(certificate["version"] == 1 and [tuple(r["labels"]) for r in records] == expected,
            "incomplete set of residue pairs")
    if args.pair:
        require(tuple(args.pair) in expected, "pair has no table")
        records = [r for r in records if r["labels"] == args.pair]
    for record in records:
        verify_pair(record, args.shared_seven)
