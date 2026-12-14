"""Check the small Hermite systems for the sextic successor-power boundary."""

from functools import cache
from math import comb

from flint import nmod_mat, nmod_poly


P = 7
PRECISION = 6
Z = nmod_poly([0, 1], P)
THREE = (1, 2, 4)
SIX = tuple(range(1, P))


@cache
def denominator_constraints(labels, orientation, multiplicity, degree):
    """Rows annihilating the possible constant digits of the denominator.

    Over F7[pi]/pi^6 solve D = kappa_s E modulo (U-z_s)^multiplicity.
    Each digit block lists D's coefficients and then E's coefficients.
    """
    width = degree + 1
    block = 2 * width
    rows = []
    for s in labels:
        z = pow(s, orientation, P)
        divisor = (Z-z)**multiplicity
        shifted_powers = [(Z-z)**j for j in range(multiplicity)]
        remainders = [Z * 0 for _ in range(width)]
        for order in range(multiplicity):
            jet = [comb(i, order) * pow(z, i-order, P) % P if i >= order else 0
                   for i in range(width)]
            for i, coefficient in enumerate(jet):
                remainders[i] += coefficient * shifted_powers[order]
            for digit in range(PRECISION):
                row = [0] * (PRECISION * block)
                offset = digit * block
                row[offset:offset+width] = jet
                for j in range(digit+1):
                    offset = (digit-j) * block + width
                    row[offset:offset+width] = [-comb(s, j+1) * a % P for a in jet]
                rows.append(row)
        assert remainders == [Z**i % divisor for i in range(width)]
    matrix = nmod_mat(rows, P)
    kernel, dimension = matrix.nullspace()
    if dimension == 0:
        return nmod_mat([[int(i == j) for j in range(width)] for i in range(width)], P)
    projected = nmod_mat([[kernel[width+i, j] for i in range(width)]
                          for j in range(dimension)], P)
    orthogonal, codimension = projected.nullspace()
    assert projected.rank() + codimension == width
    return nmod_mat(codimension, width,
                    [orthogonal[i, j] for j in range(codimension) for i in range(width)], P)


def obeys_constraints(polynomial, bound, k, orientation):
    for residue in range(P):
        degree = (bound - residue) // P
        row = nmod_mat(degree+1, 1, [int(polynomial[residue+P*i]) for i in range(degree+1)], P)
        conditions = denominator_constraints(THREE, orientation, k, degree)
        if (conditions * row).rank():
            return False
    return True


def check_three_centers(k):
    count = 0
    for orientation in (1, -1):
        roots = [pow(s, orientation, P) for s in THREE]
        centers = Z**0
        for root in roots:
            centers *= Z - root
        pole_forms = [Z**0] + [Z-c for c in range(P) if c not in roots]
        for b in range(6*k+1, 9*k+1):
            # The last row is the polynomial case, of degree at most 18k-1.
            forms = pole_forms if b < 9*k else [Z**0]
            bound = b + 5 - int(b == 9*k)
            for q in forms:
                for u in range(P):
                    x = q**(3*k) - u*centers**k if u else centers**k
                    for v in range(3):
                        denominator = x**v * q**(b-3*k*v)
                        assert denominator and denominator.degree() <= bound
                        assert not obeys_constraints(denominator, bound, k, orientation)
                        count += 1
    assert count == {2: 1092, 3: 1722}[k]
    return count


def check_six_centers():
    for k in range(2, 7):
        degree = (18*k-1) // 7
        for orientation in (1, -1):
            conditions = denominator_constraints(SIX, orientation, k, degree)
            assert conditions.rank() == degree+1
        print(f"six centers, k={k}, degree={degree}, denominator projection zero")


def check_examples():
    # At a single center, the constant pair (kappa_s,1) satisfies any number of jets.
    assert denominator_constraints((2,), 1, 3, 0).rank() == 0
    # Different labels already exclude a nonzero constant denominator in degree zero.
    assert denominator_constraints((1, 2), 1, 1, 0).rank() == 1
    for labels in (THREE, SIX):
        digits = nmod_mat([[comb(s, j+1) for s in labels] for j in range(len(labels))], P)
        assert digits.rank() == len(labels)


if __name__ == "__main__":
    check_examples()
    check_six_centers()
    for exponent in (2, 3):
        print(f"three centers, k={exponent}, rejected {check_three_centers(exponent)} forms")
