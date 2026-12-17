#!/usr/bin/env python3
"""Check the local proofs against the project's pinned Lean and Mathlib."""

import argparse
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from lean_guard import run_lean

ROOT = Path(__file__).resolve().parent
BASE_MODULES = [
    "A066023Minimum", "A066023", "A066023Bounds", "A066023Gap", "A066023Branches",
    "A066023Certificates", "A066023LowerTables", "A066023Totient",
    "A066023Lower", "A066023Denominator", "A066023Toric", "A066023Quotients",
    "A066023LowPairs", "A066023Aurifeuillean", "A066023CubeInput", "A066023ShiftPower",
    "A066023Dependent", "A066023SmoothSolutions", "A066023RationalPowers", "A066023LowTriples", "A066023Finite", "A066023Parametric",
    "A066023FiberTrace", "A066023FiberLabels", "A066023PolynomialLift",
    "A066023PolynomialSmall", "A066023PolynomialIntegral", "A066023PolynomialFamilies",
    "A066023PolynomialCubic", "A066023PolynomialDegrees", "A066023PolynomialReduction", "A066023PolynomialFactors", "A066023PolynomialBranches", "A066023ResultantSieve",
]
THEOREMS = [
    "A066023.Smooth.finite_nonpowers", "A066023.Smooth.eventually_no_smooth_interior",
    "A066023.Dependent.rational_power_height", "A066023.Dependent.no_two_step_divisor_chain",
    "A066023.Dependent.rational_power_max", "A066023.Dependent.no_divisor_chain",
    "A066023.Parametric.five_factors_of_infinite_parameters", "A066023.Parametric.five_cyclotomic_factors",
    "A066023.Parametric.finite_good_input_parameters", "A066023.Parametric.finite_parameters_of_input_factors",
    "A066023.cube_of_le_fifty", "A066023.quadratic_lift_bound",
    "A066023.rational_lift_bound", "A066023.Branches.no_two_prime_powers",
    "A066023.totient_343_obstruction", "A066023.Lower.totient_2401_below_square",
    "A066023.denominator_totient_growth", "A066023.Toric.cubic_gap_fourth",
    "A066023.quotient_convergent", "A066023.seventh_power_quotient_gap",
    "A066023.LowPairs.no_pair", "A066023.Aurifeuillean.cube_of_at_most_three",
    "A066023.LowTriples.no_triple", "A066023.Dependent.admissible_dependent_iff", "A066023.Dependent.no_common_power",
    "A066023.CubeInput.cube_of_large_factor", "A066023.ShiftPower.prime_power_bound",
    "A066023.Parametric.classify_polynomial", "A066023.Parametric.classify_polynomial_lift",
    "A066023.Parametric.polynomial_of_cubic_degree", "A066023.Parametric.finite_parameters_of_degree_ratio",
    "A066023.ResultantSieve.raw_sieve", "A066023.ResultantSieve.shifted_sieve",
    "A066023.Parametric.finite_monic_polynomial_parameters", "A066023.Parametric.finite_small_polynomial_parameters",
    "A066023.Parametric.classify_polynomial_small_input", "A066023.Parametric.classify_integral_good_reduction",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

QUOTIENT_MODULES = [
    "QuotientSeparation", "Density", "PadeIntegers", "PadePolynomial", "PadeDeterminant",
    "PadeBounds", "PadeForms", "PadeGap", "Thue", "PadeMirror", "PadeNeighbors",
    "QuotientDistance", "Logarithmic", "HermiteCoefficients", "HermitePrimitive", "HermiteBounds",
    "OneSided", "AdjacentPowers", "HermiteSeparation", "PairedTransfer", "HermiteInterval",
    "HermitePairs", "RationalQuotientGap", "AdjacentBelow", "BennettSeven", "PowerClassObstruction",
    "PowerClassUniqueness", "ClassSpacing", "ClassDensity", "RothReduction", "PolynomialGap",
    "PolynomialMoments", "QuotientBranch", "PolynomialQuotients", "ShiftedProducts",
    "QuotientUniqueness", "QuotientMultiplicity", "CubicQuotient", "Kronecker", "ShiftedSmooth",
    "PolyTools", "LocalCert", "CubicBarrier", "BinomialJets", "JetContact", "JetApproximation", "JetEvaluation",
]
QUOTIENT_THEOREMS = [
    "ShiftedSmooth.chart_finite", "ShiftedSmooth.ray_finite", "ShiftedSmooth.finite_shifted",
    "ShiftedSmooth.minimum_large_prime",
    "Quotient.separated_below_cube", "Quotient.density_zero_below_eight_sevenths",
    "Pade.bounded_binomial", "Pade.minimum_ratio_tends_to_infinity",
    "Pade.minimum_avoids_seventh_powers", "Hermite.upper_distance", "Hermite.product_plus_one",
    "Hermite.lower_rigidity", "Hermite.lower_one", "Hermite.exclude_power_class",
    "Hermite.unique_binary_unit", "Hermite.rational_ratio_injective", "Hermite.quotient_class_unique",
    "Quotient.power_class_spacing", "Quotient.part_is_power_free",
    "Quotient.density_one_large_power_free_part", "Parametric.degree_gap",
    "Parametric.finite_parameters_below_degree_gap", "Parametric.no_fifths_numerator",
    "Parametric.finite_parameters_fifths_numerator", "Quotient.minimum_part_diverges_of_roth",
    "Superelliptic.no_single_branch", "Superelliptic.finite_polynomial_quotient",
    "Hermite.rational_quotient_gap", "Hermite.last_occurrence", "Quotient.last_of_height", "Quotient.no_third_input",
    "Quotient.minimum_no_three", "Hermite.product_small_positive_shifts",
    "Hermite.bounded_positive_shifted_products", "Jets.seventh_jet", "Quotient.logarithmic_rate_of_size",
]


def array_declaration(name, element_type, items):
    parts = []
    names = []
    for start in range(0, len(items), 48):
        portion = f"{name}Part{start // 48}"
        names.append(portion)
        rows = ",\n  ".join(",".join(items[i:min(i + 4, start + 48)])
                             for i in range(start, min(start + 48, len(items)), 4))
        parts.append(f"private def {portion} : Array {element_type} := #[\n  {rows}]\n")
    while len(names) > 1:
        names = ["(" + " ++ ".join(names[i:i + 2]) + ")" for i in range(0, len(names), 2)]
    parts.append(f"private def {name} : Array {element_type} := {names[0]}\n")
    return "\n".join(parts)


def certificate_dependencies(nodes, indices):
    needed = set()
    pending = list(indices)
    while pending:
        index = pending.pop()
        if index not in needed:
            needed.add(index)
            pending.extend(j for j, _ in nodes[index][2])
    return sorted(needed)


def extra_crt_modulus(n, nodes, row):
    """For an expensive row, find one more certified prime power dividing Φ₁₄(n)."""
    i, a, j, b = row
    step = nodes[i][0]**a * nodes[j][0]**b
    cost = (49 if b else 7) * (n**3 // step + 1)
    if cost <= 5000:
        return None
    remainder = (n**7 + 1) // ((n + 1) * step)
    refs = [(i, a), (j, b)] if b else [(i, a)]
    used = {nodes[k][0] for k, _ in refs}
    largest = 1
    extra = None
    for k, (prime, _, _) in enumerate(nodes):
        if prime in used or remainder % prime:
            continue
        power, exponent = prime, 1
        while remainder % (power * prime) == 0:
            power *= prime
            exponent += 1
        if power > largest:
            largest, extra = power, (k, exponent)
    return [*refs, extra] if extra else None


def prime_proofs(nodes, indices):
    from generate_a066023_finite_cubes import prime_declaration

    return "\n\n".join(prime_declaration(i, nodes) for i in certificate_dependencies(nodes, indices))


def crt_section(n, nodes, refs, shared_primes=False):
    certs = "" if shared_primes else prime_proofs(nodes, (i for i, _ in refs))
    primes = [f"⟨{nodes[i][0]},prime{i}⟩" for i, _ in refs]
    values = ", ".join(f"({k},{e})" for k, (_, e) in enumerate(refs))
    return f"""{certs}

{array_declaration("primes", "PrimeValue", primes)}
private def refs : List Ref := [{values}]
private theorem checked : checkClasses primes {n} refs 1 0 = true := by decide +kernel

theorem gap {{n m : ℕ}} (hn : {n} ≤ n) (hN : n ≤ {n}) (lo : n < m) (hi : m < n^3) :
    ¬n^7+1∣m^7+1 := by
  have eq : n = {n} := by omega
  subst n
  intro hd
  exact classes_sound primes {n} lo hi hd refs 1 0 (by decide) (Nat.mod_one m).symm checked
"""


def join_section_gaps(cuts, prefix):
    start, end = cuts[0], cuts[-1] - 1
    lines = [f"theorem gap {{n m : ℕ}} (hn : {start} ≤ n) (hN : n ≤ {end}) "
             "(lo : n < m) (hi : m < n^3) : ¬n^7+1∣m^7+1 := by"]
    for lo, stop in zip(cuts[:-2], cuts[1:-1]):
        lines.extend([f"  by_cases h : n ≤ {stop-1}", f"  · exact {prefix}{lo}.gap (by omega) h lo hi"])
    lines.append(f"  exact {prefix}{cuts[-2]}.gap (by omega) hN lo hi")
    return "\n".join(lines)


def pratt_section(start, nodes, rows):
    """Prove each input separately, sharing Pratt witnesses within this module."""
    refs = [[(i, a), (j, b)] if b else [(i, a)] for i, a, j, b in rows]
    parts = [prime_proofs(nodes, (i for row in refs for i, _ in row))]
    for n, row in enumerate(refs, start):
        parts.extend([f"namespace Row{n}", crt_section(n, nodes, row, shared_primes=True), f"end Row{n}"])
    parts.append(join_section_gaps(range(start, start + len(rows) + 1), "Row"))
    return "\n\n".join(parts)


def finite_modules(stage, first=2, last=5000, certificate="a066023-through-5000.json.gz"):
    """Emit five-input Pratt checks before the hundred-input modules that import them."""
    with gzip.open(ROOT / "certificates" / certificate, "rt") as file:
        data = json.load(file)
    nodes, rows = data["nodes"], data["rows"]
    if len(rows) != last - first + 1:
        raise ValueError(f"expected one row for every n from {first} through {last}")
    modules = []
    for end in range(100 * ((first + 99) // 100), last + 1, 100):
        start = max(first, end - 99)
        extra = {}
        cuts = {*range(start, end + 1, 5), end + 1}
        for n in range(start, end + 1):
            refs = extra_crt_modulus(n, nodes, rows[n-first])
            if refs:
                extra[n] = refs
                cuts.update((n, n + 1))
        cuts = sorted(cuts)
        namespace = f"A066023.Finite.Interval{end}"
        header = ["import A066023MultiFinite", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
        parts = []
        for lo, stop in zip(cuts, cuts[1:]):
            if lo in extra:
                section = crt_section(lo, nodes, extra[lo])
            else:
                section = pratt_section(lo, nodes, rows[lo-first:stop-first])
            module = f"A066023Section{lo}To{stop-1}"
            body = [*header, f"namespace {namespace}.Part{lo}", section, f"end {namespace}.Part{lo}"]
            (stage / f"{module}.lean").write_text("\n\n".join(body) + "\n")
            modules.append(module)
            parts.append(f"import {module}")
        parts.append(f"namespace {namespace}")
        parts.extend([join_section_gaps(cuts, "Part"), f"end {namespace}"])
        module = f"A066023Interval{end}"
        (stage / f"{module}.lean").write_text("\n\n".join(parts) + "\n")
        modules.append(module)
    return modules


def thousand_block_modules(stage, first_end, last_end):
    """Assemble the independent hundred-input checks in blocks of one thousand."""
    blocks = []
    for end in range(first_end, last_end + 1, 1000):
        start = max(2, end - 999)
        endpoints = list(range(end - 900, end + 1, 100))
        imports = [f"import A066023Interval{i}" for i in endpoints]
        lines = [*imports, "namespace A066023", f"namespace Block{end}",
                 f"theorem gap {{n m : ℕ}} (hn : {start} ≤ n) (hN : n ≤ {end})",
                 "    (lo : n < m) (hi : m < n^3) : ¬n^7+1∣m^7+1 := by"]
        for i in endpoints[:-1]:
            lines.extend([f"  by_cases h : n ≤ {i}",
                          f"  · exact Finite.Interval{i}.gap (by omega) h lo hi"])
        lines.extend([f"  exact Finite.Interval{end}.gap (by omega) hN lo hi",
                      f"end Block{end}", "end A066023"])
        name = f"A066023Block{end}"
        (stage / f"{name}.lean").write_text("\n".join(lines) + "\n")
        blocks.append(name)
    return blocks


def extended_range_modules(stage, milestones=(10000, 20000)):
    blocks = thousand_block_modules(stage, 6000, milestones[-1])
    aggregates = []
    for last in milestones:
        ends = list(range(6000, last + 1, 1000))
        lines = ["import A066023FiniteRange", *(f"import A066023Block{i}" for i in ends),
                 "namespace A066023", f"theorem cube_through_{last} {{n : ℕ}} (hn : 1 < n) (hN : n ≤ {last}) :",
                 "    OMA.S_oeis_a066023.a n=n^3 := by", "  apply cube_of_gap hn", "  intro m lo hi",
                 "  by_cases base : n ≤ 5000", "  · exact gap_through_5000 hn base lo hi"]
        for i in ends[:-1]:
            lines.extend([f"  by_cases h : n ≤ {i}", f"  · exact Block{i}.gap (by omega) h lo hi"])
        lines.extend([f"  exact Block{last}.gap (by omega) hN lo hi", "end A066023"])
        name = f"A066023Through{last}"
        (stage / f"{name}.lean").write_text("\n".join(lines) + "\n")
        aggregates.append(name)
    return blocks, aggregates


def local_module(stage, module):
    source = ROOT / f"{module}.lean"
    if not source.is_file():
        source = ROOT / "proofs" / f"{module}.lean"
    shutil.copyfile(source, stage / source.name)


def verify(stage, project, jobs, finite, two_primes=False, shared_seven=False, regions=False,
           tail=False, extended_finite=False, cube_charts=False, quotient_growth=False, square_panels=False, sparse_powers=False,
           binary_three=False, through_50000=False, *, base_modules=BASE_MODULES, theorems=THEOREMS):
    regions = regions or cube_charts or square_panels
    shared_seven = shared_seven or square_panels
    extended_finite = extended_finite or square_panels or cube_charts or through_50000
    environment = project / ".oma" / "formal-conjectures"
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    lean_path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"],
                                        cwd=environment, text=True).strip()
    lean = subprocess.check_output([lake, "env", "which", "lean"],
                                   cwd=environment, text=True).strip()
    env = dict(os.environ, LEAN_PATH=f"{stage}:{lean_path}")
    upstream = {
        "OMAStatements.S_oeis_a066023": "statements/oeis-a066023.lean",
        "OMAReductions.R_oeis_a066023_R1": "reductions/oeis-a066023.R1.lean",
    }
    for module, name in upstream.items():
        target = stage / (module.replace(".", "/") + ".lean")
        target.parent.mkdir(exist_ok=True)
        shutil.copyfile(project / name, target)
    for module in base_modules:
        local_module(stage, module)

    def compile_module(module):
        source = stage / (module.replace(".", "/") + ".lean")
        argv = [lean, "-R", str(stage), "-o", str(source.with_suffix(".olean")), str(source)]
        proc = run_lean(argv, cwd=environment, env=env, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, text=True)
        if proc.returncode:
            raise RuntimeError(f"{module} failed\n{proc.stdout}")
        return proc.stdout

    def generated_modules(names):
        for name in names:
            compile_module(name)
            print(f"Verified {name}", flush=True)

    generated_modules([*upstream, *base_modules])
    imports = list(base_modules)
    audited = list(theorems)
    checked_local = set(base_modules)
    if finite:
        for module in ("A066023Pratt", "A066023MultiFinite"):
            local_module(stage, module)
            compile_module(module)
            checked_local.add(module)
        generated_modules(finite_modules(stage))
        for module in ("A066023FiniteRangeCore", "A066023FiniteRange"):
            local_module(stage, module)
            compile_module(module)
        local_module(stage, "A066023Descent")
        compile_module("A066023Descent")
        imports.extend(["A066023FiniteRange", "A066023Descent"])
        audited.extend(["A066023.square_descent", "A066023.complementary_descent", "A066023.minimum_cube_iff_cube_dvd_square", "A066023.square_input_iff"])
        audited.append("A066023.cube_through_5000")

    def local_modules(names):
        for name in names:
            if name in checked_local:
                continue
            local_module(stage, name)
            compile_module(name)
            checked_local.add(name)
            print(f"Verified {name}", flush=True)

    if sparse_powers or binary_three:
        from generate_a066023_sparse_tables import generate as sparse_tables
        local_modules(["A066023Kronecker", "A066023PowerDigits", "A066023SparseBlocks",
                       "A066023SparseBinomial", "A066023SparsePlaces", "A066023SparseCluster",
                       "A066023SparseChecks", "A066023SparsePure"])
        generated_modules(sparse_tables(stage))
        compile_module("A066023SparseTables")
        local_modules(["A066023SparseInputs", "A066023SparseApprox", "A066023SparseBands",
                       "A066023SparseTransfer", "A066023SparseGap", "A066023SparseDigits"])
        imports.extend(["A066023SparseInputs", "A066023SparseDigits"])
        audited.extend(["A066023.Sparse.no_signed_binomial", "A066023.Sparse.no_sum_of_base_powers",
                        "A066023.Sparse.no_difference_of_base_powers", "A066023.Sparse.sparse_exponent_bound",
                        "A066023.Sparse.standard_digit_count", "A066023.Sparse.binary_run_count"])

        local_modules(["A066023NonnegativeCharts", "A066023ExponentCharts", "A066023IndependentSlices",
                       "A066023IndependentDigits", "A066023SparseBasePairs", "A066023DigitForms",
                       "A066023DigitFormCuts", "A066023TwoBitQuotient", "A066023TwoBitTransport",
                       "A066023TwoBitClasses", "A066023TwoBitInputs"])
        imports.extend(["A066023SparseBasePairs", "A066023TwoBitInputs"])
        audited.extend(["A066023.DigitCharts.hyperplane", "A066023.DigitCharts.finite_of_covered",
                        "A066023.DigitCharts.finite_sparse_gcd", "A066023.DigitCharts.finite_sparse_divisibility",
                        "A066023.TwoBits.transport", "A066023.TwoBits.two_input_positions",
                        "A066023.TwoBits.ordinary_output_bound"])

    if binary_three:
        from generate_a066023_binary_three import generate_small
        from generate_a066023_binary_rows import FIRST, generate_one, generate_dispatch
        local_modules(["A066023BinaryThreeSmall", "A066023BinaryIsolation", "A066023BinaryCluster",
                       "A066023BinaryTerms", "A066023BinaryGeometry", "A066023BinaryMerge",
                       "A066023BinaryRows", "A066023BinaryDispatch", "A066023BinaryTrinomial"])
        generated_modules(generate_small(stage))
        compile_module("A066023BinaryThreeFinite")
        generated_modules([generate_one(stage, row) for row in range(len(FIRST))])
        generated_modules(generate_dispatch(stage))
        compile_module("A066023BinaryThreeLarge")
        local_modules(["A066023BinarySolutions"])
        imports.append("A066023BinarySolutions")
        audited.extend(["A066023.BinaryThree.no_signed_trinomial", "A066023.BinaryThree.no_three_binary_powers",
                        "A066023.BinaryThree.four_binary_ones"])

    if quotient_growth:
        local_modules(["A066023PolynomialRadicals", "A066023ABC"])
        imports.extend(["A066023PolynomialRadicals", "A066023ABC"])
        audited.extend(["A066023.Parametric.degree_gap_ramification", "A066023.Parametric.degree_gap_with_gcd",
                        "A066023.ABC.radical_bound", "A066023.ABC.conditional_height"])
        names = ["A066023" + name for name in QUOTIENT_MODULES]
        local_modules(names)
        imports.extend(names)
        from generate_a066023_cubic_quotients import generate as cubic_approximants
        generated_modules(cubic_approximants(stage))
        local_modules(["A066023CubicRange", "A066023JetSpacing", "A066023CubicClass",
                       "A066023ClassJets", "A066023ClassBarrier", "A066023ClassCertified"])
        from generate_a066023_class_barriers import generate as class_approximants
        generated_modules(class_approximants(stage))
        local_modules(["A066023ClassRanges", "A066023UniformCubic", "A066023UniformRank",
                       "A066023CoefficientMass", "A066023ShortAuxiliary", "A066023UniformRows",
                       "A066023RowSize", "A066023RowSpecialization", "A066023UniformError",
                       "A066023UniformConstruction", "A066023CubicParts", "A066023PartSpacing",
                       "A066023PartRanges", "A066023RationalClass", "A066023CanonicalClasses"])
        imports.extend(["A066023JetSpacing", "A066023CanonicalClasses"])
        audited.extend(["A066023.CubicQuotient.class_superpolynomial_spacing",
                        "A066023.CubicQuotient.eventually_no_repeat_of_forms",
                        "A066023.CubicQuotient.eventually_no_class_of_forms",
                        "A066023.Jets.short_auxiliary", "A066023.Jets.independent_at_rational",
                        "A066023.Jets.Rows.row_contact", "A066023.CubicQuotient.uniform_forms_proved",
                        "A066023.CubicQuotient.eventually_no_class", "A066023.CubicQuotient.eventually_no_repeat",
                        "A066023.CubicQuotient.bounded_repeated_inputs",
                        "A066023.CubicQuotient.bounded_part_collisions", "A066023.CubicQuotient.canonical_parts_diverge",
                        "A066023.CubicQuotient.rational_class_height", "A066023.CubicQuotient.minimum_iff_canonical_part"])
        audited.append("A066023.CubicQuotient.superpolynomial_spacing")
        audited.extend(["A066023.CubicQuotient.gap_twelve", "A066023.CubicQuotient.gap_forty_nine"])
        audited.extend("A066023." + theorem for theorem in QUOTIENT_THEOREMS)

    if extended_finite:
        milestones = [10000, 20000]
        generated_modules(finite_modules(stage, 5001, 20000, "a066023-5001-20000.json.gz"))
        if through_50000:
            generated_modules(finite_modules(stage, 20001, 50000, "a066023-20001-50000.json.gz"))
            milestones.append(50000)
        blocks, aggregates = extended_range_modules(stage, milestones)
        generated_modules(blocks)
        generated_modules(aggregates)
        imports.extend(aggregates)
        audited.extend(f"A066023.cube_through_{end}" for end in milestones)

    if two_primes or shared_seven or regions or tail:
        local_modules(["A066023Kronecker", "A066023PolyTools", "A066023LocalCert",
                       "A066023CellBound", "A066023PackedData"])
    if two_primes or shared_seven or regions or tail:
        local_modules(["A066023Isolation"])
    if two_primes or shared_seven or tail:
        local_modules(["A066023Record", "A066023PairContext"])
    if two_primes or shared_seven:
        from generate_a066023_pairs import generate
        local_modules(["A066023TwoPrimeReduction"])
        for group in generate(stage):
            generated_modules(group)
        local_modules(["A066023TwoPrimes"])
        imports.append("A066023TwoPrimes")
        audited.append("A066023.cube_of_at_most_two")
        if shared_seven:
            local_modules(["A066023SevenContext", "A066023SevenReduction"])
            for group in generate(stage, shared=True):
                generated_modules(group)
            local_modules(["A066023SevenPrimes"])
            local_modules(["A066023Partition", "A066023ResidueReduction", "A066023ThirdResidue"])
            imports.extend(["A066023SevenPrimes", "A066023ThirdResidue"])
            audited.extend(["A066023.needs_third_cyclotomic_residue", "A066023.totient_with_shared_prime"])
            audited.append("A066023.cube_of_at_most_two_except_seven")
    if regions:
        from generate_a066023_regions import generate as generate_regions, generate_rational
        local_modules(["A066023Weighted", "A066023WeightedRoots", "A066023Regions"])
        generated_modules(generate_regions(stage))
        local_modules(["A066023Fractional", "A066023SlopeBounds"])
        imports.extend(["A066023Fractional", "A066023SlopeBounds"])
        audited.extend(["A066023.totient_2401_below_five_halves", "A066023.shifted_slope_two_thirds",
                        "A066023.shifted_slope_three_quarters", "A066023.shifted_upper_two_thirds"])
        from generate_a066023_heights import generate as generate_heights
        local_modules(["A066023Height", "A066023SmallHeight"])
        generated_modules(generate_heights(stage))
        local_modules(["A066023HeightBounds", "A066023Digits", "A066023PowerDigits", "A066023RationalDigits"])
        imports.extend(["A066023HeightBounds", "A066023Digits", "A066023PowerDigits", "A066023RationalDigits"])
        audited.append("A066023.Digits.rational_signed_digit_bound")
        audited.extend(["A066023.shifted_numerator_three_eighths", "A066023.Digits.signed_digit_bound",
                        "A066023.Digits.no_three_signed_digits", "A066023.Parametric.power_input_digit_bound"])
        from generate_a066023_edges import generate as generate_edges
        local_modules(["A066023Edge"])
        generated_modules(generate_edges(stage))
        local_modules(["A066023EdgeBounds", "A066023LargeFactor", "A066023CardRegions"])
        generated_modules(generate_regions(stage, certificate="a066023-eight-thirds.json.gz"))
        local_modules(["A066023EightThirds"])
        generated_modules(generate_regions(stage, certificate="a066023-prime-counts.json.gz"))
        local_modules(["A066023PrimeCounts"])
        imports.extend(["A066023EdgeBounds", "A066023LargeFactor", "A066023EightThirds", "A066023PrimeCounts"])
        audited.extend(["A066023.cube_gap_nine_tenths", "A066023.LargeFactor.prime_power_bound",
                        "A066023.four_below_eight_thirds_of_lift", "A066023.totient_16807_below_five_thirds"])
        local_modules(["A066023Augmented"])
        generated_modules(generate_regions(stage, certificate="a066023-augmented.json.gz"))
        local_modules(["A066023Dominant", "A066023DominantHeight", "A066023DominantReduction", "A066023DominantExamples",
                       "A066023ResidueBlocks"])
        local_modules(["A066023RationalWeights"])
        generated_modules(generate_rational(stage))
        local_modules(["A066023RationalSlopes"])
        from generate_a066023_regions import slope_four_fifths
        for group in slope_four_fifths(stage):
            generated_modules(group)
        local_modules(["A066023SlopeRefinement", "A066023QuotientSeparation",
                       "A066023LargePrimeInputs", "A066023PositiveDensity", "A066023PrimaryDensity"])
        imports.extend(["A066023SlopeRefinement", "A066023PositiveDensity", "A066023PrimaryDensity"])
        local_modules(["A066023DivisorCount", "A066023SlopeNorm", "A066023SlopeSize",
                       "A066023EndpointBoxes", "A066023EndpointProducts", "A066023EndpointDensity",
                       "A066023EndpointTransfer", "A066023SemigroupCount", "A066023SemigroupMeans",
                       "A066023SlopeMinimal", "A066023RescaledSlopes", "A066023LogEndpoints", "A066023RescaledDensity", "A066023Positions"])
        imports.extend(["A066023SemigroupMeans", "A066023LogEndpoints", "A066023RescaledDensity", "A066023Positions"])
        local_modules(["A066023ResultantHeight", "A066023ShiftHeight", "A066023Subdivision",
                       "A066023SubdivisionCount", "A066023SupportDescent", "A066023SupportCount",
                       "A066023SupportShift", "A066023SupportDensity", "A066023SupportRankin", "A066023ComplementaryCubic",
                       "A066023ComplementaryExamples", "A066023FifteenthPower"])
        imports.extend(["A066023SubdivisionCount", "A066023SupportRankin", "A066023ComplementaryExamples",
                        "A066023FifteenthPower"])
        audited.extend(["A066023.Subdivision.positive", "A066023.Subdivision.dvd", "A066023.Subdivision.height",
                        "A066023.Subdivision.contains", "A066023.Subdivision.count",
                        "A066023.SupportDescent.exception_count", "A066023.SupportDescent.shifted_exception_count",
                        "A066023.SupportDescent.Sieve.fixed_count", "A066023.SupportDescent.Sieve.weighted_union",
                        "A066023.SupportDescent.smooth_weight_exp", "A066023.SupportDescent.smooth_log_weight",
                        "A066023.SupportDescent.minimum_shifted_density", "A066023.SupportDescent.minimum_new_prime_density",
                        "A066023.ComplementaryCubic.cube_of_large_primary", "A066023.ComplementaryCubic.cube_at_20103",
                        "A066023.FifteenthPower.cube_of_large_primary", "A066023.FifteenthPower.cube_of_phi210_primary"])
        audited.extend(["A066023.DivisorCount.subpower", "A066023.SlopeNorm.cyclo_dvd",
                        "A066023.SlopeNorm.integer_pos", "A066023.SlopeNorm.integer_bound",
                        "A066023.SlopeNorm.count_candidates", "A066023.SlopeNorm.product_count",
                        "A066023.SlopeNorm.weighted_power_saving", "A066023.SlopeNorm.weighted_density_zero",
                        "A066023.SlopeNorm.clear_density", "A066023.SlopeNorm.minimum_of_clear",
                        "A066023.PrimaryDistribution.finite_count", "A066023.PrimaryDistribution.controlled_density",
                        "A066023.PrimaryDistribution.endpoint_density", "A066023.SlopeNorm.minimal_dvd",
                        "A066023.SlopeNorm.unit_count", "A066023.SlopeNorm.log_count",
                        "A066023.SlopeNorm.multiple_log_count", "A066023.SlopeNorm.rare_at_prime_scale",
                        "A066023.SlopeNorm.rescaled_minimal_parameters", "A066023.SlopeNorm.scaled_density_zero",
                        "A066023.SlopeNorm.strong_of_means", "A066023.SlopeNorm.multiple_gap",
                        "A066023.Position.position_dvd", "A066023.Position.positions_bound",
                        "A066023.Position.pointwise_height", "A066023.Position.position_density_zero"])
        if extended_finite:
            local_modules(["A066023PositionQuarters"])
            imports.append("A066023PositionQuarters")
            audited.append("A066023.Position.denominator_gt_four")
        audited.extend(["A066023.shifted_slope_four_fifths", "A066023.rational_slope_four_fifths",
                        "A066023.shifted_height_ninth", "A066023.square_minimum_exceeds_cube",
                        "A066023.large_prime_inputs_count", "A066023.large_prime_member",
                        "A066023.three_halves_density_of_mertens", "A066023.three_halves_of_primary_part",
                        "A066023.small_primary_of_split", "A066023.primary_density_transfer",
                        "A066023.density_constant_gt_two_fifths"])
        imports.extend(["A066023DominantExamples", "A066023ResidueBlocks", "A066023RationalSlopes"])
        audited.extend(["A066023.rational_slope_two_thirds", "A066023.rational_slope_three_quarters", "A066023.rational_cube_gap"])
        audited.extend(["A066023.residueBlock_coprime", "A066023.residueBlock_product", "A066023.residueBlock_weight"])
        audited.extend(["A066023.dominant_block_bound", "A066023.cube_of_weighted_primary_product",
                        "A066023.cube_of_large_primary_height", "A066023.DominantExamples.cube_at_1459617791"])
        audited.extend(["A066023.dominant_power_bound", "A066023.cube_of_three_dominant_factors"])
        audited.extend(["A066023.cube_of_dominant_prime", "A066023.dominant_prime_lift_gap"])
        if two_primes or shared_seven:
            local_modules(["A066023FactorConsequences"])
            imports.append("A066023FactorConsequences")
            audited.extend(["A066023.totient_2401_of_nonintegral_ratio", "A066023.totient_2401_below_eight_thirds"])
    if square_panels:
        from generate_a066023_signed import shifted as signed_rules, cover as signed_cover
        from generate_a066023_square_panels import groups as square_rules, covers as square_covers, all_labels
        local_modules(["A066023SignedRegions", "A066023SignedCandidates", "A066023SquarePanel",
                       "A066023MixedLocal", "A066023MixedPanel"])
        generated_modules(signed_rules(stage, "four"))
        generated_modules(signed_cover(stage, "four"))
        generated_modules(square_rules(stage))
        generated_modules(square_covers(stage))
        generated_modules(all_labels(stage))
        local_modules(["A066023SquareRoots"])
        imports.append("A066023SquareRoots")
        audited.extend(["A066023.A066023SignedFour.needs_primes", "A066023.four_primes_of_square_or_multiple",
                        "A066023.totient_16807_of_square_or_multiple"])
    if cube_charts:
        from generate_a066023_cube_charts import generate as cube_rules, covers as cube_covers
        from generate_a066023_finite_cubes import intervals as cube_intervals, assemble as cube_ranges
        local_modules(["A066023ThreeCandidates", "A066023CubeLift", "A066023CubeSieve", "A066023CubeUnit",
                       "A066023CubeChart", "A066023CubeCertificates", "A066023CubeIsolation", "A066023Pratt", "A066023MultiFinite"])
        generated_modules(cube_intervals(stage))
        for group in cube_ranges(stage):
            generated_modules(group)
        generated_modules(cube_rules(stage))
        generated_modules(cube_covers(stage))
        from generate_a066023_cube_ratios import generate as cube_ratios
        from generate_a066023_cube_blocks import generate as cube_blocks, cover as block_cover
        from generate_a066023_cross_ratios import generate as cross_ratios
        local_modules(["A066023CubeThreePrimes", "A066023Taylor", "A066023CubeRatio",
                       "A066023CubeRatioBound", "A066023CubeRatioRule", "A066023CrossRatio",
                       "A066023CrossBound", "A066023CubeTwoBlocks", "A066023CubeTwoBounds",
                       "A066023CubeTwoRules"])
        generated_modules(cube_ratios(stage))
        generated_modules(cube_blocks(stage))
        generated_modules([block_cover(stage)])
        for group in cross_ratios(stage):
            generated_modules(group)
        local_modules(["A066023CubeHeight", "A066023CubeFactorClasses", "A066023CrossGap"])
        from proofs.check_a066023_primary_triples import generate as primary_covers
        local_modules(["A066023PrimaryInterpolation", "A066023PrimaryAuxiliary", "A066023PrimaryExample",
                       "A066023PrimaryProfiles", "A066023PrimaryProfileBound", "A066023PrimaryTriples",
                       "A066023PrimaryCofactor"])
        for five_halves in (False, True):
            *leaves, cover = primary_covers(stage, five_halves)
            generated_modules(leaves)
            generated_modules([cover])
        imports.extend(["A066023PrimaryExample", "A066023PrimeTripleCover", "A066023PrimeHalfCover"])
        audited.extend(["A066023.PrimaryAuxiliary.cube_of_primary_ten_thirds",
                        "A066023.PrimaryExample.cube_at_1000036000432001728",
                        "A066023.PrimaryTriples.cube_of_three_primary_eight_thirds",
                        "A066023.PrimaryProfiles.cube_of_three_primary_five_halves",
                        "A066023.PrimaryProfiles.cube_of_two_primary_small_cofactor"])
        imports.extend(["A066023CubeFactorClasses", "A066023CrossGap"])
        audited.extend(["A066023.CubeRatio.cube_of_cofactor_height", "A066023.cube_of_seven_times_primary",
                        "A066023.cube_of_two_complementary_primes", "A066023.CrossRatio.denominator_growth"])
        imports.extend(["A066023ThreeCandidates", "A066023CubeUnit", "A066023CubeThreePrimes"])
        audited.extend(["A066023.ThreeCandidates.square_lt_largest_factor", "A066023.ThreeCandidates.cube_iff_three_tests",
                        "A066023.Parametric.power_input_rational_digit_bound", "A066023.CubeLift.cofactor_denominator_bound",
                        "A066023.CubeLift.cube_of_small_cyclotomic_power", "A066023.cube_inputs_through_20000",
                        "A066023.CubeChart.needs_four_complementary_labels",
                        "A066023.CubeChart.cube_of_three_complementary_primes"])
    if tail:
        from generate_a066023_tail import generate as generate_tail
        local_modules(["A066023Tail"])
        generated_modules(generate_tail(stage))
        local_modules(["A066023Remainder"])
        imports.append("A066023Remainder")
        audited.extend(["A066023.cyclotomic_remainder_growth", "A066023.two_residue_remainder_growth"])
        if shared_seven:
            local_modules(["A066023CurveTail", "A066023CurveSieve", "A066023QuadraticCurves"])
            imports.append("A066023QuadraticCurves")
            audited.append("A066023.CurveSieve.finite_quadratic_equation")
    commands = [*(f"import {s}" for s in imports), *(f"#print axioms {s}" for s in audited)]
    (stage / "Audit.lean").write_text("\n".join(commands) + "\n")
    output = compile_module("Audit")
    for theorem in audited:
        match = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", output)
        if not match or set(match[1].split(", ")) - ALLOWED_AXIOMS:
            raise RuntimeError(f"unexpected axiom audit for {theorem}\n{output}")
    print(output.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=ROOT / "open-math-agents")
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=1,
                        help="accepted for compatibility; Lean checks run one at a time")
    parser.add_argument("--skip-finite-table", action="store_true")
    parser.add_argument("--extended-finite", action="store_true", help="also check all inputs from 5001 through 20000")
    parser.add_argument("--through-50000", action="store_true",
                        help="check all inputs through 50000, including the extended finite range")
    parser.add_argument("--two-primes", action="store_true",
                        help="compile the 241 local interval certificates, requires python-flint")
    parser.add_argument("--shared-seven", action="store_true",
                        help="also allow 7 as a third prime, implies --two-primes")
    parser.add_argument("--regions", action="store_true",
                        help="compile the bounds for shifted ratios and m² ≤ n⁵, requires python-flint")
    parser.add_argument("--tail", action="store_true",
                        help="check the quantitative bound for the remaining cyclotomic divisor")
    parser.add_argument("--cube-charts", action="store_true",
                        help="verify the cyclotomic residue certificates for cubes, implies --regions")
    parser.add_argument("--square-panels", action="store_true",
                        help="check the square and multiple exclusions, implies --regions, --shared-seven, and --extended-finite")
    parser.add_argument("--quotient-growth", action="store_true",
                        help="check the binomial Thue, quotient growth, spacing, and degree-gap proofs")
    parser.add_argument("--sparse-powers", action="store_true",
                        help="check signed binomials and digit-count bounds for power inputs")
    parser.add_argument("--binary-three", action="store_true",
                        help="check the three-term binary expansion for every input exponent, including its tables")
    args = parser.parse_args()
    if args.skip_finite_table and (args.two_primes or args.shared_seven or args.regions or args.extended_finite
                                   or args.cube_charts or args.square_panels or args.through_50000):
        parser.error("the extended proofs use the finite-range theorem")
    with tempfile.TemporaryDirectory(prefix="verify-a066023-") as tmp:
        verify(Path(tmp), args.project.resolve(), args.jobs, not args.skip_finite_table,
               args.two_primes, args.shared_seven, args.regions, args.tail, args.extended_finite,
               args.cube_charts, args.quotient_growth, args.square_panels, args.sparse_powers, args.binary_three,
               through_50000=args.through_50000)
