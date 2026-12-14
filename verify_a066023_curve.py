"""Rebuild the fixed-curve lemmas and report their Lean axioms."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from lean_guard import run_lean
from verify_a066023 import ALLOWED_AXIOMS, local_module
from verify_a066023_range import ENVIRONMENT, lean_environment

MODULES = (
    "A066023FiberTrace",
    "A066023FiberLabels",
    "A066023PolynomialLift",
    "A066023PolynomialSmall",
    "A066023PolynomialCubic",
    "A066023CurveFibers",
    "A066023CurveDescent",
    "A066023CurveFactors",
    "A066023CurveNorm",
    "A066023CurveOrder",
    "A066023CurveRotation",
    "A066023CurveClosest",
    "A066023CurveDisks",
    "A066023CurvePoints",
    "A066023CurveGalois",
    "A066023CurveSparse",
    "A066023CurveResidue",
    "A066023CurveQuadratic",
    "A066023CurveHigh",
    "A066023CurveAffine",
    "A066023CurveSeven",
    "A066023CurveIntegers",
    "A066023CurveSevenMod",
    "A066023CurveField",
    "A066023CurveKappa",
    "A066023CurveKappaRank",
    "A066023CurveRows",
    "A066023CurveCross",
    "A066023CurveInterpolation",
    "A066023CurveCluster",
    "A066023CurveGrowth",
    "A066023CurveCoords",
    "A066023CurveLocalFactors",
    "A066023CurveLocalInput",
    "A066023CurveLocalOutput",
    "A066023CurveSix",
    "A066023CurveResidual",
    "A066023DegreeSevenRoots",
    "A066023CurveInertia",
    "A066023DegreeSevenOrder",
    "A066023DegreeSevenOuter",
    "A066023DegreeSevenClosest",
    "A066023DegreeSevenBoundaries",
    "A066023DegreeSevenGrid",
    "A066023CurveBranchTrace",
    "A066023CurveTraceMoments",
    "A066023CurveTraceAffine",
    "A066023CurveBranchScale",
    "A066023CurveSparseAffine",
    "A066023CurveBranchInput",
    "A066023DegreeSevenBranch",
    "A066023DegreeSevenAffine",
    "A066023DegreeSevenSlope",
    "A066023SevenCoords",
    "A066023SevenInput",
    "A066023SevenBudget",
    "A066023SevenCount",
    "A066023SevenRowUnit",
    "A066023SevenOrbit",
    "A066023SevenFull",
    "A066023SevenTriple",
    "A066023SevenGroups",
    "A066023SevenEliminate",
    "A066023CurveSevenFinal",
    "A066023CurveHigher",
    "A066023CurveDiskModel",
    "A066023CurveDiskCompare",
    "A066023CurveAnchor",
    "A066023CurveThirty",
    "A066023CurveDiskFibers",
    "A066023CurveResidueCount",
    "A066023CurveDiskMass",
    "A066023CurveMixed",
    "A066023CurveSingle",
    "A066023CurveFirstVariation",
    "A066023CurveExpansion",
    "A066023CurveTwoPoints",
    "A066023CurveMultiplicity",
    "A066023CurveSimple",
    "A066023CurveGap",
    "A066023CurveHigherBranch",
    "A066023CurveHigherAffine",
    "A066023HigherCoords",
    "A066023HigherInput",
    "A066023HigherBudget",
    "A066023HigherOutput",
    "A066023HigherVanish",
    "A066023HigherSlope",
    "A066023HigherDifference",
    "A066023HigherDerivative",
    "A066023HigherContact",
    "A066023HigherUnit",
    "A066023HigherEnlarge",
    "A066023HigherRing",
    "A066023HigherNorms",
    "A066023HigherWideOutput",
    "A066023HigherCover",
    "A066023HigherExternal",
    "A066023HigherPair",
    "A066023HigherGrowth",
    "A066023HigherRow",
    "A066023HigherTripleSmall",
    "A066023HigherTripleRoot",
    "A066023HigherTripleShape",
    "A066023HigherShift",
    "A066023HigherCubic",
    "A066023HigherTriple",
    "A066023HigherOrbit",
    "A066023HigherFourier",
    "A066023HigherFourRows",
    "A066023HigherEdge",
    "A066023HigherSurvive",
    "A066023HigherEndpoints",
    "A066023HigherFull",
    "A066023CurveEight",
    "A066023NineTriple",
    "A066023NineSwap",
    "A066023NineCubic",
    "A066023NineShape",
    "A066023NineFifth",
    "A066023NineLinear",
    "A066023NineContact",
    "A066023NineHigh",
    "A066023NineImpossible",
    "A066023NineTranslate",
    "A066023NineLast",
    "A066023CurveNine",
    "A066023CurveOnePole",
    "A066023CurveIntegerPairs",
)
NAMESPACE = "A066023.Parametric."
REQUIRED = {
    "classify_unity_small_input", "unity_of_cubic_degree", "curve_singletons",
    "curve_cyclotomic_points", "curve_sections", "curve_six_split", "curve_integer_order",
    "curve_unique_closest", "curve_six_boundaries", "curve_six_disks", "curve_six_grid",
    "curve_rotation_exists", "curve_grid_rotation", "curve_sparse_disk", "curve_freeze",
    "curve_quadratic_disk", "curve_high_unique", "curve_affine_labels", "curve_six_affine",
    "curve_six_grid_exists", "curve_seven_product", "curve_seven_factors", "curve_local_factor_reduction", "curve_local_output",
    "curve_field_frobenius", "curve_mod_faithful", "curve_kappa_independent", "curve_kappa_rank",
    "curve_pair_bound", "curve_rank_two", "curve_rank_three", "curve_no_square_row", "curve_interpolation_contradiction",
    "classification_degree_six", "classification_degree_six_plus",
    "curve_residual_factor", "degree_seven_factors", "degree_seven_primitive_points",
    "curve_rotate_order", "degree_seven_closest", "degree_seven_grid",
    "curve_trace_affine", "curve_sparse_affine", "degree_seven_affine",
    "SevenGrid.slope_le", "degree_seven_low",
    "seven_row_obstruction", "seven_triple_zero", "SevenCluster.finish", "classification_degree_seven", "classification_degree_seven_plus",
    "curve_higher_data", "HigherData.anchor", "HigherData.mixed",
    "HigherData.separate", "curve_fiber_variation", "HigherData.mixed_zero", "HigherData.simple",
    "HigherData.open_bound", "HigherData.point", "HigherData.affine", "curve_higher_affine",
    "HigherGrid.cluster", "HigherCluster.open_vanish", "HigherGrid.slope_le",
    "HigherCluster.w_degree", "HigherCluster.contact", "HigherCluster.unit_input", "HigherCluster.no_empty_pair", "HigherCluster.no_pair_eight",
    "HigherCluster.triple_small", "HigherCluster.full_eight", "HigherCluster.no_full", "higher_row_nonzero", "classification_degree_eight", "classification_degree_eight_plus",
    "HigherCluster.no_triple_nine", "HigherCluster.no_three_nine", "HigherCluster.no_zero_nine", "nine_impossible", "classification_degree_nine", "classification_degree_nine_plus", "classify_unity_through_nine",
    "curve_one_pole_obstruction", "curve_one_pole_degree",
    "curve_fixed_denominator", "curve_dvd_of_unbounded_quotients",
    "curve_one_pole_integer_pairs", "curve_finite_pairs_through_nine",
    "curve_one_pole_unbounded", "curve_one_pole_infinite_params", "curve_one_pole_infinite_inputs",
}
SPECIFICATION = """
open A066023.Parametric Polynomial
open scoped Classical
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

example {g h : ℚ[X]} (deg : g.natDegree = 6)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {u : L} (pu : IsPrimitiveRoot u 7) :
    ∃ (A : ℚ[X]) (R : ℝ) (t : Fin 7 → Fin 6 → L),
      0 < R ∧
      (∀ i j, i ≠ j → R < ‖curveCenters A u i - curveCenters A u j‖) ∧
      (∀ i, t 0 i = curveCenters A u i ∧ aeval (t 0 i) h = u^(i.val+1)) ∧
      (∀ a i, aeval (t a i) g = u^a.val ∧ (aeval (t a i) h)^7 = 1 ∧
        ‖t a i - curveCenters A u i‖ ≤ R) ∧
      Function.Injective (fun p : Fin 7 × Fin 6 => t p.1 p.2) ∧
      ∀ a, (g.map (algebraMap ℚ L) - C (u^a.val)).roots = Finset.univ.val.map (t a) :=
  curve_six_grid deg sm dv bad pu

example {g h : ℚ[X]} (deg : g.natDegree = 6)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {u : L} (pu : IsPrimitiveRoot u 7) :
    ∃ (A : ℚ[X]) (R : ℝ) (t : Fin 7 → Fin 6 → L) (v : ℕ), v ≤ 2 ∧
      0 < R ∧ (∀ i, t 0 i = curveCenters A u i) ∧
      (∀ i j, i ≠ j → R < ‖t 0 i - t 0 j‖) ∧
      (∀ a i, aeval (t a i) g = u^a.val ∧
        aeval (t a i) h = u^(i.val+1) * (u^a.val)^v ∧ ‖t a i - t 0 i‖ ≤ R) ∧
      Function.Injective (fun p : Fin 7 × Fin 6 => t p.1 p.2) ∧
      ∀ a, (g.map (algebraMap ℚ L) - C (u^a.val)).roots = Finset.univ.val.map (t a) :=
  curve_six_affine deg sm dv bad pu

example {G H : ℚ[X]} (deg : G.natDegree = 6)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classification_degree_six deg sm dv

example {g f : ℚ[X]} (deg : g.natDegree = 6)
    (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 :=
  classification_degree_six_plus deg sm dv

example {G H : ℚ[X]} (deg : G.natDegree = 7)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classification_degree_seven deg sm dv

example {g f : ℚ[X]} (deg : g.natDegree = 7)
    (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 :=
  classification_degree_seven_plus deg sm dv

example {g h : ℚ[X]} {u : PadicAlgCl 7} (lo : 8 ≤ g.natDegree) (hi : g.natDegree ≤ 9)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    ∃ v : ℕ, v < 7 ∧ ∃ t : Fin 7 → Fin 6 → PadicAlgCl 7,
      ∀ a i, aeval (t a i) g = u^a.val ∧ aeval (t a i) h = u^(i.val+1)*(u^a.val)^v := by
  obtain ⟨D⟩ := curve_higher_affine lo hi sm dv bad pu
  exact ⟨D.v,D.slope,D.t,fun a i => ⟨D.gt a i,D.ht a i⟩⟩

example {g h : ℚ[X]} {u : PadicAlgCl 7} (D : HigherGrid g h u) : D.v ≤ 3 := D.slope_le

example {g h : ℚ[X]} {u : PadicAlgCl 7} {D : HigherGrid g h u}
    (B : HigherCluster D) (pair : B.group.card = 2) (deg : g.natDegree = 8) : False :=
  B.no_pair_eight pair deg

example {G H : ℚ[X]} (deg : G.natDegree = 8)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classification_degree_eight deg sm dv

example {g f : ℚ[X]} (deg : g.natDegree = 8)
    (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 :=
  classification_degree_eight_plus deg sm dv

example {G H : ℚ[X]} (deg : G.natDegree = 9)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classification_degree_nine deg sm dv

example {g f : ℚ[X]} (deg : g.natDegree = 9)
    (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 :=
  classification_degree_nine_plus deg sm dv

example {G H : ℚ[X]} (pos : 0 < G.natDegree) (deg : G.natDegree ≤ 9)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classify_unity_through_nine pos deg sm dv

example {g f h : ℚ[X]} {z : ℚ} (pos : 0 < g.natDegree)
    (sm : f.natDegree ≤ 3*g.natDegree) (eq : f^7+1 = (g^7+1)*h)
    (one : 1 < g.eval z) (rise : g.eval z < f.eval z) (below : f.eval z < (g.eval z)^3) :
    10 ≤ g.natDegree :=
  curve_one_pole_degree pos sm eq one rise below

example {g f h : ℚ[X]} (pos : 0 < g.natDegree) (eq : f^7+1 = (g^7+1)*h)
    (pts : ∀ B : ℚ, ∃ z : ℚ, B < |z| ∧ 1 < g.eval z ∧ g.eval z < f.eval z ∧
      f.eval z < (g.eval z)^3) :
    f.natDegree ≤ 3*g.natDegree ∧ 10 ≤ g.natDegree :=
  curve_one_pole_unbounded pos eq pts

example {g f h : ℚ[X]} {denom : ℤ} (pos : 0 < g.natDegree) (eq : f^7+1 = (g^7+1)*h)
    (den : 0 < denom)
    (pts : {t : ℤ | let z := (t : ℚ) / denom; 1 < g.eval z ∧ g.eval z < f.eval z ∧
      f.eval z < (g.eval z)^3}.Infinite) :
    10 ≤ g.natDegree :=
  curve_one_pole_infinite_params pos eq den pts

example {g f h : ℚ[X]} (eq : f^7+1 = (g^7+1)*h)
    (pts : {n : ℕ | 1 < n ∧ ∃ z : ℚ, g.eval z = n ∧ g.eval z < f.eval z ∧
      f.eval z < (g.eval z)^3}.Infinite) :
    f.natDegree ≤ 3*g.natDegree ∧ 10 ≤ g.natDegree :=
  curve_one_pole_infinite_inputs eq pts

example {g : ℚ[X]} (pos : 0 < g.natDegree) :
    ∃ denom : ℤ, 0 < denom ∧ ∀ z : ℚ, ∀ n : ℤ, g.eval z = n → ∃ t : ℤ, z = (t : ℚ) / denom :=
  curve_fixed_denominator pos

example {p q : ℚ[X]} {denom : ℤ} (lp : 0 < denom) (nq : q ≠ 0)
    (points : ∀ B : ℚ, ∃ t k : ℤ, let z := (t : ℚ)/denom
      B < |z| ∧ p.eval z = q.eval z * k) : q ∣ p :=
  curve_dvd_of_unbounded_quotients lp nq points

example {g f : ℚ[X]} (pts : {p : ℕ × ℕ | 1 < p.1 ∧ p.1 < p.2 ∧ p.2 < p.1^3 ∧ p.1^7+1 ∣ p.2^7+1 ∧
      ∃ z : ℚ, g.eval z = p.1 ∧ f.eval z = p.2}.Infinite) :
    g^7+1 ∣ f^7+1 ∧ f.natDegree ≤ 3*g.natDegree ∧ 10 ≤ g.natDegree :=
  curve_one_pole_integer_pairs pts

example {g f : ℚ[X]} (deg : g.natDegree ≤ 9) :
    {p : ℕ × ℕ | 1 < p.1 ∧ p.1 < p.2 ∧ p.2 < p.1^3 ∧ p.1^7+1 ∣ p.2^7+1 ∧
      ∃ z : ℚ, g.eval z = p.1 ∧ f.eval z = p.2}.Finite :=
  curve_finite_pairs_through_nine deg
"""


def replay(stage, *, examples=False):
    lean, env, _ = lean_environment()
    # Do not search the old local build for the modules under audit.
    _, paths = env["LEAN_PATH"].split(os.pathsep, 1)
    env["LEAN_PATH"] = os.pathsep.join((str(stage), paths))
    if examples:
        path = Path(__file__).resolve().parent / "tests" / "A066023CurveBoundary.lean"
        names = ["constant_output", "cubic_output", "bounded_rational_parameters",
                 "half_integer_endpoint", "reciprocal_parameters"]
        source = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
            raise ValueError("Unproved declaration in the boundary examples")
        if re.findall(r"^(?:theorem|lemma)\s+([\w.]+)", source, re.MULTILINE) != names:
            raise ValueError("Unexpected boundary examples")
        audit_axioms(lean, env, path, "A066023.CurveBoundary.", names)
        print(f"Verified {len(names)} independent boundary examples.")
        return
    names = []
    for module in MODULES:
        print(f"Rebuilding {module}", flush=True)
        local_module(stage, module)
        path = stage / f"{module}.lean"
        source = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
            raise ValueError(f"Unproved declaration in {module}")
        names.extend(re.findall(r"^(?:theorem|lemma)\s+([\w.]+)", source, re.MULTILINE))
        run_lean([lean, "-R", str(stage), "-o", str(path.with_suffix(".olean")), str(path)],
                 env=env, cwd=ENVIRONMENT, stdout=sys.stderr, check=True)
    audit_rebuilt_modules(stage, lean, env, names)


def audit_rebuilt_modules(stage, lean, env, names):
    """Check the classification, its application to pairs and every public theorem."""
    if len(names) != len(set(names)):
        raise ValueError("Duplicate theorem name in the curve audit")
    if missing := REQUIRED.difference(names):
        raise ValueError(f"Missing results: {sorted(missing)}")
    audit = stage / "CurveAudit.lean"
    audit.write_text("".join(f"import {module}\n" for module in MODULES)
                     + SPECIFICATION
                     + "".join(f"#print axioms {NAMESPACE}{name}\n" for name in names))
    audit_axioms(lean, env, audit, NAMESPACE, names)
    checks = len(re.findall(r"^example ", SPECIFICATION, re.MULTILINE))
    print(f"Checked {checks} theorem signatures.")
    print(f"Verified {len(MODULES)} modules and {len(names)} public results.")


def audit_axioms(lean, env, audit, namespace, names):
    result = run_lean([lean, str(audit)], env=env, cwd=ENVIRONMENT, stdout=subprocess.PIPE,
                      stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    for name in names:
        full = namespace + name
        match = re.search(rf"'{re.escape(full)}' depends on axioms: \[([^\]]+)\]", result.stdout)
        if match:
            axioms = [x.strip() for x in match[1].split(",")]
            if set(axioms) - ALLOWED_AXIOMS:
                raise ValueError(f"Unexpected axioms for {full}: {axioms}")
            print(f"'{full}' depends on axioms: [{', '.join(axioms)}]")
        elif f"'{full}' does not depend on any axioms" in result.stdout:
            print(f"'{full}' does not depend on any axioms")
        else:
            raise ValueError(f"Missing axiom report for {full}\n{result.stdout}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", action="store_true",
                        help="Check only the independent degree and parameter examples")
    options = parser.parse_args()
    with TemporaryDirectory() as tmp:
        replay(Path(tmp), examples=options.examples)
