import A066023WideFactor

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (T : WideChart B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideChart.identify (W : K[X]) (deg : W.natDegree < B.group.card*7)
    (fits : ∀ i ∈ B.group, X^7-C (algebraMap F K (T.A.z i)) ∣
      W-C (algebraMap F K (diskIndex i))*(T.U.map curveRed)) :
    T.V.map curveRed = W := by
  let f (i : Fin 6) := X-C (algebraMap F K (T.A.z i))
  have d : ∏ i ∈ B.group, f i ^ 7 ∣ T.V.map curveRed-W := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj ne
      have diff : algebraMap F K (T.A.z i) ≠ algebraMap F K (T.A.z j) :=
        fun e => ne (T.A.inj hi hj ((algebraMap F K).injective e))
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr diff).isUnit).pow
    · intro i hi
      have z := fits i hi
      rw [WideChart.U,Polynomial.map_pow] at z
      have e := dvd_sub (T.A.red i hi) z
      rw [sub_sub_sub_cancel_right] at e
      unfold f; rw [sub_pow_char,←map_pow,←map_pow,ZMod.pow_card]; exact e
  have ub := T.red_bound
  have v : (T.V.map curveRed).natDegree < B.group.card*7 := by have := B.k_lt; omega
  apply sub_eq_zero.mp
  by_contra ne
  have le := natDegree_le_of_dvd d ne
  rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)] at le
  have lt := (natDegree_sub_le ..).trans_lt (max_lt v deg)
  exact lt.not_ge (by simpa [f,natDegree_pow,mul_comm] using le)

theorem WideChart.direct (basic : T.top = true ∨ B.group.card = 2)
    (dg : D.v*(B.group.card+B.k)+7 < B.group.card*7) :
    T.V.map curveRed = X^7*(T.U.map curveRed) := by
  apply T.identify
  · apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow,T.u_red_degree,add_comm]; exact dg
  intro i hi
  have e : T.A.z i = diskIndex i := by
    rw [T.ch _ hi]
    rcases basic with t|pair
    · rw [t]; rfl
    have h : i ∈ wideIndices 2 := by rw [←pair,←B.indices]; exact hi
    exact (by decide : ∀ f i, i ∈ wideIndices 2 → higherCharacter f i = diskIndex i) T.top i h
  rw [e,←sub_mul]
  exact dvd_mul_right _ _

theorem WideChart.reciprocal (tr : B.group.card = 3) (inv : T.top = false)
    (v : D.v = 3) (k : B.k = 0) (c : T.c = 1) :
    T.V.map curveRed = X^2 := by
  apply T.identify
  · rw [tr,natDegree_X_pow]; decide
  intro i hi
  have e : diskIndex i * T.A.z i = 1 := by
    rw [T.ch _ hi,inv]
    exact (by decide : ∀ j, diskIndex j*higherCharacter false j = 1) i
  have eq : (C (algebraMap F K (diskIndex i)) : K[X])*C (algebraMap F K (T.A.z i)) = 1 := by
    rw [←map_mul,←map_mul,e,map_one,map_one]
  rw [WideChart.U,Polynomial.map_pow,T.p_shape,tr,k,c,v,pow_zero,add_zero,C_1,sub_add_cancel]
  refine ⟨-C (algebraMap F K (diskIndex i))*X^2,?_⟩
  linear_combination -X^2*eq


end
end A066023.Parametric
