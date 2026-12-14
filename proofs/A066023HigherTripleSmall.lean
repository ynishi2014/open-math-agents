import A066023HigherRow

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

theorem higher_coeff_unit {P : CurveO[X]} (ne : P.map curveRed ≠ 0)
    {j : ℕ} (hj : (P.map curveRed).natDegree = j) :
    IsUnit ((P.map curveMod).coeff j) := by
  rw [coeff_map]
  apply IsUnit.map
  apply curveO_unit
  apply le_antisymm (curveIn_bound _) (le_of_not_gt fun h => ?_)
  have z := (curveRed_zero _).mpr h
  rw [←coeff_map,←hj,coeff_natDegree] at z
  exact (leadingCoeff_ne_zero.mpr ne) z

theorem HigherCluster.weighted {M : B.Model} (A : B.Output M) (i : Fin 6) (hi : i ∈ B.group) :
    X^7-C (algebraMap F S (A.z i)) ∣ C (curveWeight D.pu)*A.V.map curveMod -
      C (curveMod (curveKappa D.pu i)) *
        (C (curveWeight D.pu)*((B.input M).map curveMod)^D.v) := by
  rw [mul_left_comm (C (curveMod _)),←mul_sub]
  obtain ⟨Q,e⟩ := A.fine i hi
  refine ⟨C (curveWeight D.pu)*Q,?_⟩
  rw [e]; ring

theorem HigherCluster.triple_small {M : B.Model} (A : B.Output M) (tr : B.group.card = 3)
    (low : D.v ≤ 1) (cap : D.v = 0 →
      (C (curveWeight D.pu)*A.V.map curveMod).natDegree ≤ 13) : False := by
  obtain ⟨dp,dv,_⟩ := B.triple_bounds A tr
  have k := B.extra_bound
  have lim := Nat.mul_le_mul_right B.group.card (show g.natDegree-6 ≤ 3 by have := D.hi; omega)
  have bound := k.trans lim
  rw [tr] at bound
  have size : 2 < B.group.card := by omega
  rcases Nat.eq_zero_or_pos D.v with hv|hv
  · have e := cap hv
    apply higher_linear_row D.pu size A.inj (V := C (curveWeight D.pu)*A.V.map curveMod)
      (P := C (curveWeight D.pu)*((B.input M).map curveMod)^D.v)
      0 (by decide) (by omega) _ _ (B.weighted A)
    · simp [hv]
    · exact ⟨1,isUnit_one,by simp [hv]⟩
  · have one : D.v = 1 := by omega
    let j := B.group.card+B.k
    have hj : j < 7 := by unfold j; omega
    have j3 : 3 ≤ j := by unfold j; omega
    apply higher_linear_row D.pu size A.inj (V := C (curveWeight D.pu)*A.V.map curveMod)
      (P := C (curveWeight D.pu)*((B.input M).map curveMod)^D.v)
      j hj (by omega) _ _ (B.weighted A)
    · rw [one,pow_one]; omega
    · exact ⟨_,higher_coeff_unit (B.input_ne M) (B.input_degree M),
        by rw [one,pow_one,coeff_C_mul]⟩

theorem HigherCluster.triple_eight_left (tr : B.group.card = 3) (deg : g.natDegree = 8) :
    2 ≤ D.v ∧ (D.v = 2 → B.k = 1) := by
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  have kz := B.extra_bound
  rw [tr,deg] at kz
  refine ⟨le_of_not_gt (fun h => B.triple_small A tr (by omega)
    (fun _ => (B.triple_bounds A tr).2.2 deg)),fun eq => ?_⟩
  by_contra! ne
  have z : B.k = 0 := by omega
  have lb := B.small_slope A (by rw [eq,tr,z]; decide)
  have ub := (B.w_degree A.rep).2.1
  rw [eq,tr,z] at lb
  rw [tr,deg] at ub
  omega

end
end A066023.Parametric
