import A066023HigherShift

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven
theorem higher_zero_row {P : S[X]} (small : P.natDegree < 21)
    {z : S} (div : X^7-C z ∣ P) (j : ℕ) (hj : j < 7) :
    P.coeff j + z*P.coeff (j+7) + z^2*P.coeff (j+14) = 0 := by
  obtain ⟨q,rfl⟩ := div
  by_cases eq : q = 0
  · simp [eq]
  rw [(monic_X_pow_sub_C z (by decide : 7 ≠ 0)).natDegree_mul' eq,
    natDegree_X_pow_sub_C] at small
  rw [sub_mul,coeff_sub,coeff_sub,coeff_sub,show j+14 = j+7+7 by omega,
    coeff_X_pow_mul q 7 (j+7),coeff_X_pow_mul q 7 j,coeff_X_pow_mul',if_neg hj.not_ge,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (by omega : q.natDegree < j+7+7)]
  ring


theorem HigherCluster.cubic_coeff {M : B.Model} {r : F} {a : CurveResidue} (ne : a ≠ 0)
    (eq : (B.input M).map curveRed = C a * (X-C (algebraMap F CurveResidue r))^3) :
    let Y := higherShift r (B.input M)
    let T := C (curveWeight D.pu)*(Y.map curveMod)^3
    T.natDegree ≤ 15 ∧ T.coeff 2 = 0 ∧ ∃ c : S, IsUnit c ∧ T.coeff 9 = curveWeight D.pu*c := by
  intro Y T
  have rep : B.Rep g M.coeff⁻¹ (B.input M) := B.input_eval M
  have red : Y.map curveRed = C a * X^3 := by
    unfold Y
    rw [higher_shift_map,eq,C_mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have deg : (Y.map curveRed).natDegree = 3 := by
    rw [red,natDegree_C_mul ne,natDegree_X_pow]
  have nz : Y.map curveRed ≠ 0 := by
    rw [red]; exact mul_ne_zero (C_ne_zero.mpr ne) (pow_ne_zero _ X_ne_zero)
  have ay : curveRed (Y.coeff 3) = a := by rw [←coeff_map,red,coeff_C_mul]; simp
  let Z := C (Y.coeff 3)*X^3
  let U := Y-Z
  have du : U.natDegree ≤ 9 := by
    apply (natDegree_sub_le ..).trans
    refine max_le ((higher_shift_degree ..).trans ?_) ((natDegree_C_mul_le ..).trans
      (by rw [natDegree_X_pow]; decide))
    rw [←natDegree_map_eq_of_injective curveIn_inj (B.input M),B.link rep]
    apply (natDegree_C_mul_le ..).trans
    rw [curveScale,natDegree_comp,natDegree_map]
    exact (Nat.mul_le_mul D.hi (show (C B.origin+C B.scale*X).natDegree ≤ 1 by compute_degree)).trans
      (by decide : 9*1 ≤ 9)
  have div : C (curveUniform D.pu) ∣ U := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro j
    unfold U Z
    rw [coeff_sub,coeff_C_mul,coeff_X_pow]
    split
    · rename_i e; subst j; simp
    · rename_i e; rw [mul_zero,sub_zero]
      apply B.shift_gap rep r (j := 3) (ay.symm ▸ ne)
      change curveRed (Y.coeff j) = 0
      rw [←coeff_map,red,coeff_C_mul,coeff_X_pow,if_neg e,mul_zero]
  have killed : C (curveWeight D.pu)*(U.map curveMod)^2 = 0 := by
    obtain ⟨Q,eu⟩ := div
    have hz := curve_weight_bound D.pu (curveUniform D.pu ^ 2)
      (by rw [map_pow,curveUniform_val,norm_pow])
    rw [map_pow] at hz
    rw [eu,Polynomial.map_mul,Polynomial.map_C]
    have h := congrArg (C : S →+* S[X]) hz
    rw [map_mul,map_pow,C_0] at h
    linear_combination (Q.map curveMod)^2*h
  obtain ⟨c,unit⟩ : ∃ c, IsUnit c ∧ T.coeff 9 = curveWeight D.pu*c := by
    exact ⟨_,higher_coeff_unit (P := Y^3) (by rw [Polynomial.map_pow]; exact pow_ne_zero 3 nz)
      (j := 9) (by rw [Polynomial.map_pow,natDegree_pow,deg]),by
        rw [Polynomial.map_pow]; exact coeff_C_mul _⟩
  let b := curveMod (Y.coeff 3)
  let L₁ := C (curveWeight D.pu)*(C b^2 * (C b*X^3 + 3*U.map curveMod))
  have form : T = X^6 * L₁ := by
    have y0 : Y.map curveMod = C b * X^3 + U.map curveMod := by
      unfold U Z b
      rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_X]; abel
    unfold T L₁
    rw [y0]
    linear_combination (3*C b*X^3+U.map curveMod)*killed
  refine ⟨?_,?_,c,unit⟩
  · rw [form]
    have lb : L₁.natDegree ≤ 9 := by
      unfold L₁
      apply (natDegree_C_mul_le ..).trans
      rw [←map_pow]
      apply (natDegree_C_mul_le ..).trans
      apply (natDegree_add_le ..).trans
      refine max_le ((natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; decide)) ?_
      rw [←map_ofNat (C : S →+* S[X]) 3]
      exact (natDegree_C_mul_le ..).trans (natDegree_map_le.trans du)
    exact (natDegree_mul_le ..).trans (by rw [natDegree_X_pow]; omega)
  · rw [form,coeff_X_pow_mul',if_neg (by decide)]

end
end A066023.Parametric
