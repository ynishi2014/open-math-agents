"""Rebuild the H1 output-degree lemmas and report their Lean axioms."""

import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from lean_guard import run_lean
from verify_a066023 import ALLOWED_AXIOMS, local_module
from verify_a066023_range import ENVIRONMENT, lean_environment

MODULES = (
    "A066023OutputDegree",
    "A066023OutputElimination",
    "A066023OutputReduction",
    "A066023OutputPigeonhole",
    "A066023OutputIntegral",
    "A066023OutputLayers",
    "A066023OutputPair",
    "A066023OutputRank",
    "A066023OutputMarks",
    "A066023OutputFactors",
    "A066023OutputBridge",
    "A066023OutputCoverBound",
    "A066023OutputExchange",
    "A066023OutputColumns",
    "A066023OutputMixed",
    "A066023OutputScaledBox",
    "A066023OutputResidue",
    "A066023OutputJets",
    "A066023OutputWeightLower",
    "A066023OutputFibreTop",
    "A066023OutputObservation",
    "A066023OutputProbes",
    "A066023OutputOrders",
    "A066023OutputWeightProduct",
    "A066023OutputEquality",
    "A066023OutputJetRank",
    "A066023OutputCommon",
    "A066023OutputQuotient",
    "A066023OutputAvoid",
    "A066023OutputSeparate",
    "A066023OutputSelection",
    "A066023OutputCycloPower",
    "A066023OutputMatched",
    "A066023OutputSupport",
    "A066023OutputLeading",
    "A066023OutputPivot",
    "A066023OutputStraighten",
    "A066023OutputCycles",
    "A066023OutputSlices",
    "A066023OutputSystem",
    "A066023OutputDecode",
    "A066023OutputKernel",
    "A066023OutputIndependent",
    "A066023OutputBudget",
    "A066023OutputMatchConstruction",
    "A066023OutputTheorems",
)
NAMESPACE = "A066023.OutputDegree."
# An axiom report alone does not detect an extra theorem hypothesis.
# Type-check both conclusions independently of all intermediate constructions.
SPECIFICATION = """
open A066023.OutputDegree
example {n : ℕ} {t : ℤ} {G : Bi} (hc : Candidate n t) (hg : G ≠ 0)
    (hd : 0 < G.natDegree) (hv : value G n t = 0) :
    Real.logb 2 n ≤ 2^17 * (G.natDegree : ℝ)^2 * Real.logb 2 (2*G.natDegree)
      + 18*G.natDegree * Real.logb 2 (height G) :=
  first_inequality hc hg hd hv

example {n u : ℕ} {t : ℤ} {G : Bi} (hc : Candidate n t) (hg : G ≠ 0)
    (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : ((2^18 * (u+1)^2 * (1 + ⌈Real.logb 2 ((u+1:ℕ):ℝ)⌉₊) : ℕ):ℝ) ≤ Real.logb 2 n) :
    value G n t ≠ 0 :=
  exceptional_curve_explicit hc hg hd hm hn
"""
REQUIRED = {
    "zero_degree_nonzero", "first_inequality_of_construction", "exceptional_curve_of_output",
    "elimination_bound", "six_solutions", "subtract_multiple", "quotient_bound",
    "lt_cutoff_of_pair", "exceptional_curve_of_pair", "Candidate.high", "many_solutions",
    "no_small_space", "LowProduct.quotient_height", "LowProduct.cancel",
    "first_inequality_of_build", "exceptional_curve_of_build",
    "cutoff_eq", "boundary_nonzero", "bounded_of_cover", "finite_of_cover",
    "exchange_columns", "initial_matrix", "mixed_elimination", "scaled_solutions",
    "first_inequality_of_scaled_pair", "exceptional_curve_of_scaled_pair",
    "F_prime", "conditions_le_jet", "Jets.weight_lower", "Jets.observe", "jets_probes",
    "Jet.cancel", "wt_mul", "Jets.equality", "jets_rank", "jets_rank_contradiction",
    "common_low", "ResidualFamily.quotient", "JointlyPrimitive.resultant", "pair_of_residual",
    "MatchedFamily.residual", "first_inequality_of_matched", "exceptional_curve_of_matched",
    "pivot_relation", "straight_column", "cycle_family", "slice_eval", "layerMatrix_right",
    "decode_match", "decode_independent", "layer_solutions", "matching_budget", "build_matched",
    "cyclotomic_fourteen", "candidate_of_blocks", "output_estimate", "first_inequality",
    "exceptional_curve", "exceptional_curve_explicit", "bound_from_cover", "finite_from_cover",
}


def replay(stage):
    lean, env, _ = lean_environment()
    # Do not search the old local build for the modules under audit.
    _, paths = env["LEAN_PATH"].split(os.pathsep, 1)
    env["LEAN_PATH"] = os.pathsep.join((str(stage), paths))
    names = []
    for module in MODULES:
        local_module(stage, module)
        path = stage / f"{module}.lean"
        source = path.read_text()
        if re.search(r"\b(sorry|admit|axiom)\b", source):
            raise ValueError(f"Unproved declaration in {module}")
        names.extend(re.findall(r"^theorem\s+([\w.]+)", source, re.MULTILINE))
        run_lean([lean, "-R", str(stage), "-o", str(path.with_suffix(".olean")), str(path)],
                 env=env, cwd=ENVIRONMENT, check=True)
    if missing := REQUIRED.difference(names):
        raise ValueError(f"Missing results: {sorted(missing)}")
    audit = stage / "OutputDegreeAudit.lean"
    audit.write_text("".join(f"import {module}\n" for module in MODULES)
                     + SPECIFICATION
                     + "".join(f"#print axioms {NAMESPACE}{name}\n" for name in names))
    result = run_lean([lean, str(audit)], env=env, cwd=ENVIRONMENT, stdout=subprocess.PIPE,
                      stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    for name in names:
        full = NAMESPACE + name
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
    with TemporaryDirectory() as tmp:
        replay(Path(tmp))
