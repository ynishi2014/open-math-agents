"""Search Mathar's A066023 for counterexamples using Python and GNU factor.

Usage: python3 check_a066023.py 2 10000
All bounds are inclusive. An empty search returns 0, a counterexample returns 1.
"""
import argparse
from collections import Counter
from math import isqrt, prod
import subprocess


def negative_seventh_roots(prime, exponent):
    """All roots of x^7 = -1 modulo the given prime power."""
    modulus = prime**exponent
    if prime == 7 and exponent >= 2:
        # LTE gives v_7(x^7+1) = v_7(x+1)+1 when x is -1 modulo 7.
        return [(-1 + i * (modulus // 7)) % modulus for i in range(7)]
    if (prime - 1) % 7:
        return [modulus - 1]

    # For odd p = 1 mod 7, the unit group is cyclic and has seven roots of unity.
    power = (prime - 1) * (modulus // prime) // 7
    for base in range(2, modulus):
        if base % prime:
            generator = pow(base, power, modulus)
            if generator != 1:
                return [(-pow(generator, i, modulus)) % modulus for i in range(7)]
    raise ArithmeticError(f"No element of order 7 found modulo {modulus}")


def counterexample(n, factors):
    modulus = n**7 + 1
    prime_powers = sorted(
        ((p**e, p, e) for p, e in Counter(factors).items()), reverse=True
    )
    if prod(pe for pe, _, _ in prime_powers) != modulus:
        raise ValueError(f"Factorization mismatch for n={n}")
    step, residues = 1, [0]
    for prime_power, p, e in prime_powers:
        roots = negative_seventh_roots(p, e)
        inverse = pow(step, -1, prime_power)
        residues = [
            r + step * (((s - r) * inverse) % prime_power)
            for r in residues for s in roots
        ]
        step *= prime_power
        # Each residue now represents at most one candidate in (n, n^3).
        if step >= n**3:
            return next(
                (m for m in residues if n < m < n**3
                 and pow(m, 7, modulus) == modulus - 1),
                None,
            )
    raise ArithmeticError("The combined modulus did not reach the search bound")


def structured_inputs(first, last, count):
    """Inputs with at least count distinct prime divisors of n+1 congruent to 1 mod 7."""
    def prime(p):
        return all(p % d for d in range(2, isqrt(p) + 1))

    smallest = []
    candidate = 29
    while len(smallest) < count:
        if prime(candidate):
            smallest.append(candidate)
            if prod(smallest) > last + 1:
                return []
        candidate += 14
    limit = (last + 1) // prod(smallest[:-1])
    primes = [p for p in range(29, limit + 1, 14) if prime(p)]
    inputs = set()

    def visit(index, divisor, needed):
        if not needed:
            start = (first + divisor) // divisor
            for k in range(start, (last + 1) // divisor + 1):
                inputs.add(k * divisor - 1)
            return
        for j in range(index, len(primes) - needed + 1):
            if divisor * prod(primes[j:j + needed]) > last + 1:
                break
            visit(j + 1, divisor * primes[j], needed - 1)

    visit(0, 1, count)
    return sorted(inputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--den-primes", type=int,
                        help="only inputs whose n+1 has this many distinct primes equal to 1 mod 7 or more")
    args = parser.parse_args()
    if not 2 <= args.first <= args.last:
        parser.error("expected 2 <= first <= last")
    if args.den_primes is not None and args.den_primes < 1:
        parser.error("--den-primes must be positive")
    inputs = (range(args.first, args.last + 1) if args.den_primes is None
              else structured_inputs(args.first, args.last, args.den_primes))
    for offset in range(0, len(inputs), 50):
        ns = inputs[offset:offset + 50]
        lines = subprocess.check_output(
            ["factor", *(str(n**7 + 1) for n in ns)], text=True
        ).splitlines()
        for n, line in zip(ns, lines, strict=True):
            _, values = line.split(":")
            m = counterexample(n, [int(p) for p in values.split()])
            if m is not None:
                print(f"Counterexample: n={n}, m={m}")
                return 1
    if args.den_primes is None:
        print(f"No counterexample for {args.first} <= n <= {args.last}.")
    else:
        print(f"No counterexample in the {len(inputs)} selected inputs.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
