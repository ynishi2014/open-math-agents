"""Finite checks for the H1 Vojta application. Python 3.10+, standard library.

No tower or huge factorial is evaluated. This does not check either external
Lean declaration or establish the geometric comparison by computation.
"""
from collections import defaultdict
from itertools import combinations
from math import gcd, prod

LABELS = tuple(s for s in combinations(range(7), 3) if s[-1] >= 4)
F = {(j, 0): (-1)**j for j in range(7)}
G_SIZE = 8
PLANE_SIZE = 1152
MODULUS_POWER = 32
LAMBDA_SCALE = 2**18


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def cutoff_log(e):
    """Lambda(e) for a manageable nonnegative integer, not for a tower."""
    if type(e) is not int or e < 0:
        raise ValueError("Natural number required")
    return LAMBDA_SCALE*(e+1)**2*(1+e.bit_length())


def reduced_product(labels):
    """Monic cubic reduced coefficientwise modulo Phi_14. Keys are (X,T) degrees."""
    if tuple(labels) not in LABELS:
        raise ValueError("Expected a sorted H1 triple with maximum at least four")
    coeff = {(0, 0): 1}
    for i in labels:
        terms = defaultdict(int)
        for (a, b), c in coeff.items():
            terms[a, b+1] += c
            for j in range(i):
                terms[a+j, b] -= (-1)**j*c
        for u in range(max(a for a, _ in terms), 5, -1):
            for v in range(4):
                lead = terms.pop((u, v), 0)
                if lead:
                    for j in range(6):
                        terms[u-6+j, v] -= (-1)**j*lead
        coeff = {key: value for key, value in terms.items() if value}
    return coeff


def value(poly, x, y):
    return sum(c*x**a*y**b for (a, b), c in poly.items())


def norm(poly):
    return sum(abs(c) for c in poly.values())


def size(poly):
    return max(a+b for a, b in poly), max(a+2*b for a, b in poly), norm(poly)


def check_charts(labels):
    g = reduced_product(labels)
    d, w, c = size(g)
    require(g.get((0, 3)) == 1 and max(b for _, b in g) == 3, "Fibre infinity")
    require(max(a for a, _ in g) <= 5, "Reduction")
    require(d <= 7 and w <= 9 and c <= 64, "Polynomial bounds")
    # Each pair gives (total degree, l1 height) of a relation involving
    # the extra variable Z, over the base (x,t). Includes Z*G-F, not G-F.
    relations = {
        "G/F": (max(7, d), 7+c),
        "F/G": (max(d+1, 6), c+7),
        "t^3/G": (max(d+1, 3), c+1),
        "x^6/F": (7, 8),
        "F/t": (6, 8),
        "1/t": (2, 2),
        "1/x": (2, 2),
        "t/x^2": (3, 2),
        "x^2/t": (2, 2),
        "x/t": (2, 2),
        "1/x^2": (3, 2),
        "F": (6, 8),
        "G": (d, c+1),
        "x^4": (4, 2),
        "t^2": (2, 2),
        "1": (1, 2),
        "x": (1, 2),
        "t": (1, 2),
    }
    require(4+3 <= G_SIZE and all(k <= G_SIZE and h <= 2**G_SIZE
                                for k, h in relations.values()), "Data size")
    for x in (2, 6, 13, 26):
        f = value(F, x, 0)
        roots = [sum((-x)**j for j in range(i)) for i in labels]
        for a, b in combinations(roots, 2):
            require(gcd(a-b, f) == 1, "Fibre separation")
        # G(x,T) and the product are monic. Check the three roots modulo F(x).
        for t in roots:
            require(value(g, x, t) % f == 0, "Wrong centre")
        for t in (0, 1, x, x*x-x):
            require((value(g, x, t)-prod(t-a for a in roots)) % f == 0,
                    "Wrong congruence")
    return d, w, c


def check_plane():
    # 25 simultaneous choices of slope and three base patches.
    require(3*25-1+27 == 101, "Plane atlas dimensions")
    require(6*26 <= PLANE_SIZE and (170**24+1)**6 <= 2**PLANE_SIZE, "Norm bound")
    require(1+1+24*(1+6) == 170, "Linear equations")
    require(25**2 <= 2**10, "Direction comparison")
    counts = [sum(3+(i >= 4) for i in labels) for labels in LABELS]
    require(min(counts) == 10 and max(counts) == 12, "Cover by 24 centres")


def check_modulus():
    # Absolute bounds in units log R for log(H), log(J), log |p|+log H,
    # log |y|+log J or log |Y|+log J as appropriate to each chart.
    require(7 <= 2**3 and 64 <= 2**6, "Complex place bounds")
    lower_e = -6
    upper_c = 1+9+3
    upper_inf = 1+6
    # Order of the triples is K, D, A. Triangle bounds, allowing both signs.
    rows = {
        "F chart": (2+2+1, 1+1+1, 2+1),
        "G chart": (5+1+7, 1+1+6, 2+1),
        "fibre infinity": (4+2*2+max(-lower_e, upper_c),
                           7+2+max(-lower_e, upper_c), 2+2),
        "base infinity": (4+2+upper_inf, 7+1+upper_inf, 2+1),
        "corner": (4+2*2+upper_inf, 7+2+upper_inf, 2+2),
    }
    require(max(max(bounds) for bounds in rows.values()) <= MODULUS_POWER, "Modulus")
    return rows


def check_towers():
    g = G_SIZE
    top = 10**16*(g+1)**5
    exponent = 2*10**15*(g+2)**5
    # B = tower(3,3^(2^exponent)) < tower(5,exponent+1).
    require(3 < 2**2 and exponent+1 < top, "Tower comparison")
    # Compare coefficients after removing L_e = 1+ceil(log2(e+1)).
    # e^2, e, 1 are bounded by (e+1)^2 and L_e >= log2(2e).
    require(2**17+18 < LAMBDA_SCALE, "Exceptional hypersurfaces")
    require(2+9*MODULUS_POWER+2 < LAMBDA_SCALE, "Height error")
    return top, exponent


def verify():
    check_plane()
    curves = [check_charts(labels) for labels in LABELS]
    require(len(curves) == 31, "Number of triples")
    print("H1 labels", len(curves))
    print("Reduced cubic maxima (degree, weight, norm)", *(max(v) for v in zip(*curves)))
    print("Data sizes, plane and ruled surface", PLANE_SIZE, G_SIZE)
    for name, bounds in check_modulus().items():
        print("Modulus units", name, bounds)
    print("Top of G and inner exponent of B", *check_towers())
    print("Lambda scale", LAMBDA_SCALE)
    print("Checks only, no external proof verification or tower expansion")


if __name__ == "__main__":
    verify()
