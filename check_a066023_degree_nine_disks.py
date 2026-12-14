"""Finite field comparisons in the degree-nine polynomial proof. Python 3.10+."""

from itertools import product


def multiply(left, right, modulus_degree, rho):
    """Multiply in F_7[Z]/(Z^modulus_degree-rho)."""
    result = [0] * modulus_degree
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            quotient, remainder = divmod(i + j, modulus_degree)
            result[remainder] += a * b * pow(rho, quotient, 7)
    return [value % 7 for value in result]


def degree(polynomial):
    return max((i for i, a in enumerate(polynomial) if a), default=-1)


def comparisons():
    slopes = derivatives = 0
    for b, k in ((2, 0), (2, 1), (3, 0), (3, 1), (6, 0),
                 (6, 1), (6, 2), (6, 3)):
        powers = sorted({pow(x, b, 7) for x in range(1, 7)})
        for a, rho, constant in product(range(1, 7), powers, range(7)):
            polynomial = [0] * (b + k + 1)
            polynomial[0] = constant
            polynomial[k] -= a * rho
            polynomial[b + k] = a
            power = [1]
            for v in range(1, 7):
                power = multiply(power, polynomial, 7 * b, rho)
                if v >= 4:
                    expected_to_survive = v == 4 and k == 0
                    assert (degree(power) <= 26 * b // 6) == expected_to_survive
                    slopes += 1
            if k == 1 and b in (2, 3):
                derivative = [i * polynomial[i] for i in range(1, len(polynomial))]
                transfer = multiply(power, derivative, 7 * b, rho)
                assert degree(transfer) > 25 * b // 6
                derivatives += 1
    return slopes, derivatives


if __name__ == "__main__":
    assert multiply([0, 1], [0, 1], 2, 4) == [4, 0]
    assert multiply([0], [5], 2, 4) == [0, 0]
    print("slope comparisons and derivative obstructions:", comparisons())
