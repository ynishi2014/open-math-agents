import A066023NineFifth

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

local notation "K" => CurveResidue

theorem nine_pair_dvd {x y : K} (ne : x ≠ y) {P : K[X]}
    (dx : (X-C x)^7 ∣ P) (dy : (X-C y)^7 ∣ P) :
    (X-C x)^7*(X-C y)^7 ∣ P :=
  (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit).pow.mul_dvd dx dy

theorem nine_pair_zero {x y : K} (ne : x ≠ y) {P : K[X]} (small : P.natDegree < 14)
    (dx : (X-C x)^7 ∣ P) (dy : (X-C y)^7 ∣ P) : P = 0 := by
  by_contra h
  have le := natDegree_le_of_dvd (nine_pair_dvd ne dx dy) h
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at le
  omega

theorem nine_linear {x y s t : K} (ne : x ≠ y) {V : K[X]} (small : V.natDegree < 14)
    (dx : (X-C x)^7 ∣ V-C s) (dy : (X-C y)^7 ∣ V-C t) :
    ∃ l : K, V-C s = (X-C x)^7*C l ∧ V-C t = (X-C y)^7*C l := by
  let l := (s-t)/(x^7-y^7)
  have nz : x^7-y^7 ≠ 0 := by rw [←sub_pow_char]; exact pow_ne_zero _ (sub_ne_zero.mpr ne)
  have le : l*(x^7-y^7) = s-t := div_mul_cancel₀ _ nz
  let T := (X-C x)^7*C l+C s
  have es : T-C s = (X-C x)^7*C l := add_sub_cancel_right ..
  have et : T-C t = (X-C y)^7*C l := by
    have e := congrArg (C : K →+* K[X]) le
    simp only [map_mul,map_sub,map_pow] at e
    unfold T
    rw [sub_pow_char,sub_pow_char]
    linear_combination -e
  have eq : V-T = 0 := by
    apply nine_pair_zero ne
    · apply (natDegree_sub_le ..).trans_lt
      refine max_lt small ?_
      unfold T
      exact (natDegree_add_le ..).trans_lt (max_lt ((natDegree_mul_le ..).trans_lt
        (by rw [natDegree_pow,natDegree_X_sub_C,natDegree_C]; decide)) (by rw [natDegree_C]; decide))
    · rw [←sub_sub_sub_cancel_right V T (C s)]
      exact dvd_sub dx ⟨_,es⟩
    · rw [←sub_sub_sub_cancel_right V T (C t)]
      exact dvd_sub dy ⟨_,et⟩
  rw [sub_eq_zero.mp eq]; exact ⟨l,es,et⟩

theorem HigherCluster.zero_row {M : B.Model} (A : B.Output M) (zero : D.v = 0)
    {i : Fin 6} (hi : i ∈ B.group) :
    (X-C (curveRed (B.point hi 0)))^7 ∣
      A.V.map curveRed-C (algebraMap F K (diskIndex i)) := by
  have d := A.red i hi
  rw [zero,pow_zero,mul_one] at d
  rw [A.origin,sub_pow_char,←map_pow,←map_pow,ZMod.pow_card]; exact d

end
end A066023.Parametric
