"""Check the cyclic coefficient equations for input degree seven and output degree at most 20."""

from itertools import product

from check_a066023_degree_six_rigidity import ORDER, P, kappa, sum_scaled, times


def fourier_coefficients(d):
    coefficients = []
    for j in range(ORDER):
        terms = [(pow(6, -1, P) * pow(pow(s, d, P), -j, P), kappa(s))
                 for s in range(1, P)]
        coefficients.append(sum_scaled(terms))
    return coefficients


def check_ratios(coefficients, unit_at_lower_index):
    # Each coefficient of pi supplies a linear equation for q in F7[pi]/(pi**6).
    # For unit p2 the equation is Lj + q L(j-1) = 0; for unit p12 it is reversed.
    equations = []
    for j in (3, 4, 5):
        if unit_at_lower_index:
            known, multiplier = coefficients[j], coefficients[j - 1]
        else:
            known, multiplier = coefficients[j - 1], coefficients[j]
        target = tuple(-entry % P for entry in known)
        equations.append((multiplier, target))

    count = 0
    for ratio in product(range(P), repeat=ORDER):
        if all(times(ratio, multiplier) == target for multiplier, target in equations):
            count += 1
    assert count == 0


if __name__ == "__main__":
    for exponent in (1, -1):
        coefficients = fourier_coefficients(exponent)
        for lower_unit in (False, True):
            check_ratios(coefficients, lower_unit)
    print(f"Fourier equations exclude all {4 * P**ORDER:,} cases for degrees 19 and 20.")
