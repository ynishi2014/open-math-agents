"""Reproduce the size comparisons in the H1 tower audit, without forming a tower."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import argparse
import hashlib

PIN = "b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a"
BOUND = (235, 660, 970, 1600, 2490, 3560, 5800, 8020)
K0 = 28 * 10**16
B = 487 * 10**9
Y_X = F(56, 10_000)
TAU = F(593, 10**6)
BETA = F(523, 10**7)
C = F(716, 10**9)
L_PLUS = F(5, 4)**68 * F(7, 16) * B


def check_preprint(path):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("Source differs from the audited preprint")
    lines = raw.decode().splitlines()
    for line, term in ((1345, "Obstruction for one target"), (1386, "900X"),
                       (1800, "sigma"), (2186, "Euclidean"), (2232, "Local approximation"),
                       (2491, "sigma_0"), (2809, "B^4"), (3645, "H/K"), (4034, "901X")):
        assert term in lines[line-1], (line, term)


def copying_set_nonempty(positions, length):
    """Whether floor(length**(1/positions)/2) >= 1, without forming 2**positions."""
    if positions <= 0 or length < 0:
        raise ValueError("positive number of positions and nonnegative length required")
    return length.bit_length() > positions


def sqrt_bounds(x, scale=10**42):
    if x < 0:
        raise ValueError("negative radicand")
    k = isqrt(x.numerator * scale**2 // x.denominator)
    return F(k, scale), F(k+1, scale)


def ln2_bounds():
    # 2 atanh(1/3), with a geometric bound on the remaining positive series.
    x = F(1, 3)
    lo = 2*sum(x**(2*j+1)/(2*j+1) for j in range(48))
    return lo, lo+2*x**97/(97*(1-x*x))


def exact_checks():
    lo, hi = ln2_bounds()
    assert 102559 < lo*2**56/B < hi*2**56/B < 102560
    assert 2**57 < K0+256 < 2**58
    assert Y_X * B == 2_727_200_000
    assert 20200 * Y_X == F("113.12") and 20190 * Y_X == F("113.064")
    assert 7019 * Y_X == F("39.3064") and 2019 * Y_X == F("11.3064")
    assert 2000 * Y_X == F("11.2") and 2040 * Y_X == F("11.424")
    assert 5000 * Y_X == 28 and 10 * Y_X == F(".056")
    assert 1 + 2**72*(2*K0+40) < 2**200
    assert 2**58 < (2*K0+40)*lo < (2*K0+40)*hi < 2**59
    assert 51 / (F(1, 1534)-F(1, 1536)) == 60_083_712
    assert 22*582169*582170 / (F(1, 1532)-F(1, 1534)) == 8761444371814774640
    assert F(994, 1000)*2**68 > 4096*10**17*hi+1
    assert 1_701_605 < L_PLUS/B < 1_701_606
    transport = (26 + F(29, 20)*F(23, 100)*L_PLUS) / F(".99")
    assert 279157015621971648 < transport < 279157015621971649
    assert F(".23")*L_PLUS/hi > 274973143204489333
    assert F(".23")*L_PLUS/lo < 274973143204489334
    assert 64*58 < 3713
    a, b = sqrt_bounds(1+TAU**2)
    c, d = sqrt_bounds(2820**2+TAU**2)
    for gap in ((a+c-2821)/2, (b+d-2821)/2):
        assert F("8.79434168e-8") < gap < F("8.79434169e-8")
        assert 481179989407 < 129912/(F("3.07")*gap) < 481179989408
        assert 7842974344 < 8/(C-F("8.13")*gap) < 7842974345
        assert 1571 < F("3.07")*gap*B-129912 < 1572
        assert 488 < (C-F("8.13")*gap)*B-8 < 489
        assert F("11.13493") < F("1.5")*(F("4.39")+129911/(gap*B)) < F("11.13494")
    common = F(".047")*F(".41")*BETA
    assert common == F(".000001007821")
    assert 483858255574 < 50*2824/(common-C) < 483858255575
    single = (F(377500, 2)-3910000*TAU)*F(".59")*BETA
    assert single - (F(".5")+TAU)*F("11.4352") == F(".02833171049")
    assert B*(common-C) > 50*2824
    assert 2*(36*150**4) < 2**36
    assert 34 < F(BOUND[-1], BOUND[0]) < 35
    # 2^(N/2)*sqrt(N/(20 ln 2))/4096 > 10000 already for N=50.
    assert copying_set_nonempty(50, 2**50)
    assert not copying_set_nonempty(50, 2**50-1)
    assert 2**50 * 50 > 20*hi*(4096*10000)**2
    return transport


def report():
    threshold = exact_checks()
    print("H1 tower audit | rational comparisons passed")
    print("floor of transport threshold for k0", threshold.numerator//threshold.denominator)
    print("floor of common error threshold for B", 483858255574)
    print("floor of first and second final thresholds for B", 481179989407, 7842974344)
    print("L lower bound at N=50, m>=2^N, Lambda_m<=5h: >10000")
    print("k, L cutoff, L/k, L/k^4, S/10, cutoff/(k log2(phi)/2)")
    with localcontext() as ctx:
        ctx.prec = 55
        phi = (D(1)+D(5).sqrt())/2
        slope = phi.ln()/(2*D(2).ln())
        for k, v in enumerate(BOUND, 7):
            height = D(v)*10**6
            s = (height*D(2).ln()/(2*height).ln()).sqrt().sqrt()
            print(f"{k} {height} {height/k:.0f} {height/k**4:.0f} {s/10:.3f} "
                  f"{height/(slope*k):.0f}")
        print(f"log2(phi)/2 = {slope:.12f}")
        print(f"L(14)/L(7) = {D(BOUND[-1])/BOUND[0]:.6f}")
        print("k=15, coarse bound from S<150:", 36*150**4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preprint", type=Path)
    args = parser.parse_args()
    if args.preprint:
        check_preprint(args.preprint)
    report()
