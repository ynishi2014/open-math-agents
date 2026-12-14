"""Check the two height computations on small examples (Python 3.10+).

This checks arithmetic on rational points. It does not verify the external
height theorem, find its exceptional curves or prove the asymptotic count.
"""
from math import gcd, prod


def prime_support(value):
    """Prime factors without multiplicities, for small positive integers."""
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer")
    factors = set()
    p = 2
    while p*p <= value:
        if value % p == 0:
            factors.add(p)
            while value % p == 0:
                value //= p
        p += 1 if p == 2 else 2
    if value > 1:
        factors.add(value)
    return factors


def six_lines(n, m):
    """Return exp(count) and exp(h_{K+D}) on (-n^7,-m^7)."""
    if not (type(n) is int and type(m) is int and 1 < n < m):
        raise ValueError("Expected integers 1 < n < m")
    x, y = -n**7, -m**7
    hits = set().union(*(prime_support(abs(a)) for a in (x, x-1, y, y-1)))
    return prod(hits), abs(x*y)


def blowup(n, m):
    """Return the common divisor and exp(h_B) for the 16 sections."""
    if not (type(n) is int and type(m) is int and 1 < n < m):
        raise ValueError("Expected integers 1 < n < m")
    values = [(n**7+1)*m**j for j in range(8)]
    values.extend((m**7+1)*n**j for j in range(8))
    common = gcd(*values)
    return common, max(values)//common


def check_examples():
    """The known solutions m=n^3 and m=n+2(n^7+1) test both formulas."""
    count = 0
    for n in range(2, 11):
        for m in (n**3, n+2*(n**7+1)):
            if m > n**3 and n > 2:
                continue  # Keep the trial divisions small.
            radical, height = six_lines(n, m)
            hits = prime_support(n) | prime_support(m) | prime_support(m**7+1)
            if radical != prod(hits) or radical > 2*n*m**8:
                raise ArithmeticError(("six lines", n, m))
            common, base = blowup(n, m)
            if common != n**7+1 or base != m**7 or height != (n*m)**7:
                raise ArithmeticError(("blowup", n, m))
            if m == n**3:
                # exp(h_KD - count - eps*h_A) >= n/2, eps = 1/14.
                if 2**14*height**13 < n**14*radical**14:
                    raise ArithmeticError(("six-line slope", n, m))
                # exp(16*h_KD - h_A) = n^23 at the endpoint.
                if (n*m)**(6*16) != base**16*(n*m)*base*n**23:
                    raise ArithmeticError(("blowup slope", n, m))
            count += 1
    return count


if __name__ == "__main__":
    print("Pointwise checks including m=n^3:", check_examples())
    print("Six lines: eps=1/14. Blowup: t=8, eps=1/16.")
    print("No computation of exceptional curves or exponent threshold.")
