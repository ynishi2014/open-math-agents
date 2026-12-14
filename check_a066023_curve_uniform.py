"""Trace obstruction for finite input families, and limits of the disk proof.

Python 3.10+ with python-flint 0.9.0. A positive result of the sieve
means only that a necessary test passed. No bound is imposed on H's height.
"""

from collections import Counter
from itertools import product
from math import comb, gcd
from flint import fmpz_poly, nmod_poly

X = fmpz_poly([0, 1])
PHI = fmpz_poly([1]*7)
PRIMES = (29, 43, 71, 113, 127, 197)


def dickson(n, x):
    """D_n(x,1) = z^n+z^(-n) for x=z+z^(-1)."""
    if n < 0:
        raise ValueError("negative index")
    a, b = 2, x
    for _ in range(n):
        a, b = b, x*b-a
    return a


def tails(n):
    """All ternary polynomials of degree exactly n with either leading sign."""
    for coeffs in product((-1, 0, 1), repeat=n):
        for sign in (-1, 1):
            yield fmpz_poly([*coeffs, sign])


def inputs():
    """Return (family, numerator of G-1, denominator of G-1)."""
    for den in (7, 49, 343):
        for i in range(4, 9):
            for f in tails(i):
                yield "cyclotomic", PHI*f, den
        for shift in (0, 1, 2):
            for i in range(3):
                for f in tails(i):
                    yield "double", PHI*PHI(X+shift)*f, den
        u = X**2
        for i in (2, 3, 4):
            for f in tails(i):
                yield "quadratic", (u**3+7*u**2+14*u+7)*f(u), den
        for i in range(10, 15):
            for c in (-7, -1, 1, 7):
                yield "cyclic", X**i-c, den
    for w in range(3, 13):
        for s in (-1, 1):
            for j in (1, 2, 3, 1000003, 1000033):
                yield "Chebyshev", dickson(14, X)-dickson(7, s*w), 1218*s*j
    # Force a pole at 2 in the parameters. 2^7 D_7(w/2) = w^7-28w^5+224w^3-448w.
    for w in range(5, 24, 2):
        q = w**7-28*w**5+224*w**3-448*w
        for s in (-1, 1):
            yield "ChebyshevQ", 128*dickson(14, X)-q, 1218*s


def small_part_degree(f, m):
    """Degree supported on irreducibles of degrees dividing m, with multiplicity."""
    if f.is_zero() or m not in (1, 2):
        raise ValueError("nonzero polynomial and m=1,2 required")
    p = f.modulus()
    x = nmod_poly([0, 1], p)
    total = 0
    while f.degree() > 0:
        h = f.gcd(pow(x, p**m, f)-x)
        if h.degree() == 0:
            break
        total += h.degree()
        f = f // h
    return total


def targets(p):
    ys = tuple(y for y in range(2, p) if pow(y, 7, p) == 1)
    if len(ys) != 6:
        raise ValueError("a split prime is required")
    return ys


ROOTS = {p: targets(p) for p in PRIMES}


def exclude(num, den, m, primes=PRIMES):
    """Return an obstructing (prime, primitive value, available degree) or None."""
    if not den or num.degree() < 6*m or m not in (1, 2):
        raise ValueError("invalid input degree or denominator")
    for p in primes:
        if den % p == 0 or num.leading_coefficient() % p == 0:
            continue
        a = nmod_poly(list(num), p)
        for y in ROOTS[p]:
            n = small_part_degree(a+den*(1-y), m)
            if n < 4*m:
                return p, y, n
    return None


def search():
    counts, rejected, seen = Counter(), Counter(), set()
    survivors = []
    for tag, num, den in inputs():
        d = num.degree()
        if not 10 <= d <= 14:
            raise ValueError("unplanned degree")
        coeffs = tuple(map(int, num))
        g = gcd(*coeffs, den) * (1 if den > 0 else -1)
        key = (tuple(c//g for c in coeffs), den//g)
        if key in seen:
            continue  # count an overlapping family only at its first occurrence
        seen.add(key)
        counts[tag, d] += 1
        for m in range(1, d//6+1):
            witness = exclude(num, den, m)
            if witness is None:
                survivors.append((tag, key, m))
            else:
                rejected[d, m, witness[0]] += 1
    return counts, rejected, survivors


def moment_examples():
    """Enumerate b(0)=b(1)=0 with the first two binomial sums zero."""
    histogram = Counter()
    for tail in product(range(7), repeat=5):
        if all(sum(comb(t, j) for t in tail) % 7 == 0 for j in (1, 2)):
            histogram[sum(comb(t, 3) for t in tail) % 7] += 1
    return tuple(histogram[i] for i in range(7))


def budget(d):
    if d < 6:
        raise ValueError("six centers required")
    r = d-6
    return (4-r, 7*d-30, max(0, 11-d), d-1, 3*d-1, 2*d+5, (2*d+5)//6,
            4*d+5, 3*d+6, (3*d-1)//3, r//2+(2*d+5)//2, 3*d)


def main():
    print("Six-center proof, assuming m=1")
    print("d | anchor gap, outside budget, points, derivative cap, raw, quotient, sparse,"
          " v5, v4, pair, triple, full")
    for d in range(6, 15):
        print(d, *budget(d))
    print("third moment histogram after two constraints:", moment_examples())
    counts, rejected, survivors = search()
    print("input families | degrees 10 through 14")
    for tag in sorted({t for t, d in counts}):
        print(tag, *(counts[tag, d] for d in range(10, 15)))
    print("d m | obstruction by prime", *PRIMES)
    for d in range(10, 15):
        for m in range(1, d//6+1):
            print(d, m, *(rejected[d, m, p] for p in PRIMES))
    print("distinct inputs", sum(counts.values()))
    print("excluded (input,m) pairs", sum(rejected.values()))
    print("unresolved (input,m) pairs", len(survivors))
    for row in survivors:
        print(row)


if __name__ == "__main__":
    main()
