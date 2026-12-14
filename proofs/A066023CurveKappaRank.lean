import A066023CurveKappa

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

local notation "F" => ZMod 7
local notation "R" => CurveModSeven

theorem curve_kappa_independent {u : L} (pu : IsPrimitiveRoot u 7) :
    LinearIndependent F (fun i => curveMod (curveKappa pu i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g eq i
  let P := ∑ j, C (g j) * kappaPoly j
  have small : P.natDegree < 6 := by
    apply Nat.lt_succ_of_le
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le ..).trans (by rw [kappaPoly_degree]; omega)
  have zero : P = 0 := by
    apply curve_mod_faithful pu P small
    unfold P
    simp only [map_sum,map_mul,aeval_C,←curveKappa_mod]
    simpa only [Algebra.smul_def] using eq
  have pick : P.coeff i.val - P.coeff (i.val+1) = g i := by
    unfold P
    rw [finsetSum_coeff,finsetSum_coeff,←Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [coeff_C_mul,kappaPoly_coeff]
    · intro j _ ji
      have iff : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      simp [coeff_C_mul,kappaPoly_coeff,iff]
    · simp
  rw [zero,coeff_zero,coeff_zero,sub_zero] at pick
  exact pick.symm

/-- A polynomial over O/7 with prime-field arguments and values κᵢ times
the same unit needs at least as many coefficients as there are labels. -/
theorem curve_kappa_rank {u : L} (pu : IsPrimitiveRoot u 7) (S : Finset (Fin 6))
    {n : ℕ} (w : Fin n → R) (d : R) (unit : IsUnit d)
    (inSpan : ∀ i ∈ S, curveMod (curveKappa pu i) * d ∈ Submodule.span F (Set.range w)) :
    S.card ≤ n := by
  classical
  let y (i : S) := curveMod (curveKappa pu i) * d
  have indep : LinearIndependent F y := by
    apply Fintype.linearIndependent_iff.mpr
    intro g eq i
    apply Fintype.linearIndependent_iff.mp
      ((curve_kappa_independent pu).comp (fun j : S => j.val) Subtype.val_injective) g _ i
    apply unit.mul_left_inj.mp
    rw [zero_mul,Finset.sum_mul]
    simpa only [y,Function.comp_apply,smul_mul_assoc] using eq
  have inc : Submodule.span F (Set.range y) ≤ Submodule.span F (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact inSpan _ i.property
  have := Module.Finite.span_of_finite F (Set.finite_range w)
  have bound : Module.finrank F (Submodule.span F (Set.range w)) ≤ Fintype.card (Fin n) :=
    finrank_range_le_card w
  have h := (Submodule.finrank_mono inc).trans bound
  rw [finrank_span_eq_card indep] at h
  simpa using h

end
end A066023.Parametric
