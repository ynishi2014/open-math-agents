import A066023NineShape

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "K" => CurveResidue

theorem nine_fifth {a b : K} (an : a ≠ 0) (bn : b ≠ 0) (c : K) :
    ((ninePoly a b c)^3).coeff 5 ≠ 0 := by
  have e : (ninePoly a b c)^3 =
      C (a^3)*X^9+C (3*a^2*b)*X^7+C (3*a^2*c)*X^6+C (3*a*b^2)*X^5+
      C (6*a*b*c)*X^4+C (3*a*c^2+b^3)*X^3+C (3*b^2*c)*X^2+C (3*b*c^2)*X+C (c^3) := by
    simp only [ninePoly,map_add,map_mul,map_pow,map_ofNat]; ring
  have three : (3:K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F K).injective).mpr
      (by decide : (3:F) ≠ 0)
  rw [e]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  norm_num
  exact ⟨⟨three,an⟩,bn⟩

theorem nine_fifth_row {V P : K[X]} (dv : V.natDegree ≤ 9) (dp : P.natDegree ≤ 9)
    {z s : K} (div : X^7-C z ∣ V-C s*P) (m : K) :
    (V.comp (X+C m)).coeff 5 = s*(P.comp (X+C m)).coeff 5 := by
  have d : X^7-C (z-m^7) ∣ V.comp (X+C m)-C s*P.comp (X+C m) := by
    obtain ⟨Q,h⟩ := div
    refine ⟨Q.comp (X+C m),?_⟩
    rw [←C_mul_comp,←sub_comp,h,mul_comp,sub_comp,pow_comp,X_comp,C_comp,add_pow_char,
      ←map_pow,map_sub]
    ring
  have v := (higher_shift_degree V m).trans dv
  have p := (higher_shift_degree P m).trans dp
  have e := higher_two_rows (by omega : (P.comp (X+C m)).natDegree < 14)
    (by omega) d (by decide : 5 < 7)
  rwa [coeff_eq_zero_of_natDegree_lt (by omega : (V.comp (X+C m)).natDegree < 5+7),
    coeff_eq_zero_of_natDegree_lt (by omega : (P.comp (X+C m)).natDegree < 5+7),
    mul_zero,add_zero,add_zero] at e
variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherCluster.no_three_nine (pair : B.group.card = 2) (one : B.k = 1)
    (three : D.v = 3) : False := by
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp B.two
  obtain ⟨m,r,a,b,_,_,an,bn,eq,_⟩ := B.nine_shape M pair one hi hj ne
  have dv : (A.V.map curveRed).natDegree ≤ 9 := by
    have le := (B.w_degree A.rep).1
    rw [pair,one] at le
    omega
  have dp : (((B.input M).map curveRed)^D.v).natDegree ≤ 9 := by
    rw [natDegree_pow,B.input_degree,pair,one,three]
  have e := (nine_fifth_row dv dp (A.red i hi) m).symm.trans (nine_fifth_row dv dp (A.red j hj) m)
  rw [pow_comp,eq,three] at e
  have same := (algebraMap F K).injective (mul_right_cancel₀
    (nine_fifth an bn (curveRed (B.mu M))) e)
  exact ne ((by decide : ∀ i j, diskIndex i = diskIndex j → i = j) i j same)

end
end A066023.Parametric
