import A066023HigherEndpoints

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

theorem higher_character_choice {z : Fin 6 → F} (h : curveOrbit z) :
    ∃ (m n : F) (top : Bool), n ≠ 0 ∧ ∀ i, z i-m = n*higherCharacter top i := by
  obtain ⟨m,n,nn,eq|eq⟩ := h
  · exact ⟨m,n,true,nn,fun i => by simp [eq,higherCharacter]⟩
  · refine ⟨m,n,false,nn,fun i => ?_⟩
    have unit := (by decide : ∀ i, diskIndex i ^ 6 = 1) i
    change z i-m = n*diskIndex i^5
    rw [←show z i*diskIndex i-m*diskIndex i=n by rw [eq,add_sub_cancel_left],
      ←sub_mul,mul_assoc,←pow_succ',unit,mul_one]

theorem HigherCluster.no_full (full : B.group = Finset.univ) : False := by
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  have mem (i) : i ∈ B.group := by simp [full]
  obtain ⟨m,n,top,nn,eq⟩ := higher_character_choice (B.orbit D.pu mem A.z A.inj A.origin)
  let Y := higherShift m (B.input M)
  let P := Y.map curveRed
  let V := (higherShift m A.V).map curveMod
  obtain ⟨dy,dp⟩ := B.shift_input M m
  change P.natDegree = _ at dp
  rw [full,Finset.card_univ,Fintype.card_fin] at dp
  have nz : P ≠ 0 := by intro e; rw [e,natDegree_zero] at dp; omega
  have low : P.natTrailingDegree ≤ 6 := B.low_index A full m
  let ℓ := if top then P.natDegree else P.natTrailingDegree
  have unit : curveRed (Y.coeff ℓ) ≠ 0 := by
    rw [←coeff_map]
    change P.coeff ℓ ≠ 0
    unfold ℓ
    split
    · rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz
    · exact coeff_natTrailingDegree_ne_zero.mpr nz
  have gap (i) (exc : 0 < higherExcess top i ℓ) : curveUniform D.pu ∣ Y.coeff i := by
    apply B.shift_gap (B.input_eval M) m unit
    rw [←coeff_map]
    change P.coeff i = 0
    cases top <;> simp [higherExcess,ℓ] at exc
    · exact coeff_eq_zero_of_lt_natTrailingDegree exc
    · exact coeff_eq_zero_of_natDegree_lt exc
  have endpt (i) (exc : 6 < higherExcess top i ℓ) : Y.coeff i = 0 := by
    apply coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt dy ?_)
    cases top <;> simp [higherExcess,ℓ] at exc <;> omega
  have sm : ℓ ≤ 9 := by
    have d : P.natDegree ≤ 9 := natDegree_map_le.trans dy
    unfold ℓ; split <;> omega
  obtain ⟨j,hj,neq⟩ := higher_row_nonzero D.pu top ℓ Y gap endpt unit D.v
    ((Nat.mul_le_mul D.slope_le sm).trans_lt (by decide : 3*9 < 28)) n nn
  have deg : ((Y.map curveMod)^D.v).natDegree < 28 := by
    apply natDegree_pow_le.trans_lt
    exact (Nat.mul_le_mul D.slope_le (natDegree_map_le.trans dy)).trans_lt (by decide : 3*9 < 28)
  have dv : V.natDegree < 28 := natDegree_map_le.trans_lt ((higher_shift_degree ..).trans_lt
    ((B.w_degree A.rep).2.2.trans_lt (by have := D.hi; omega)))
  apply neq (higher_fourier_row D.pu top n deg dv ?_ j hj)
  intro i
  unfold V Y
  rw [higher_shift_map,higher_shift_map,←pow_comp,←eq,map_sub]
  exact higher_shift_div _ (by rw [←map_pow,ZMod.pow_card]) (A.fine i (mem i))

end
end A066023.Parametric
