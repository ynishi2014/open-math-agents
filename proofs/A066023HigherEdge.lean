import A066023HigherFourRows

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u : L}

/-- Distance past the highest or lowest surviving coefficient. -/
def higherExcess (top : Bool) (i n : ℕ) := if top then i-n else n-i

theorem higher_power_tail (pu : IsPrimitiveRoot u 7) (top : Bool) (ℓ : ℕ) (P : CurveO[X])
    (gap : ∀ i, 0 < higherExcess top i ℓ → curveUniform pu ∣ P.coeff i)
    (endpt : ∀ i, 6 < higherExcess top i ℓ → P.coeff i = 0)
    (v j e : ℕ) (far : 6*e < higherExcess top j (v*ℓ)) :
    curveUniform pu^(e+1) ∣ (P^v).coeff j := by
  induction v generalizing j e with
  | zero =>
    have ne : j ≠ 0 := by intro h; simp [h,higherExcess] at far
    simp [coeff_one,ne]
  | succ v ih =>
    rw [pow_succ P,coeff_mul]
    apply Finset.dvd_sum
    intro p hp
    have eq : p.1+p.2 = j := by simpa using hp
    by_cases large : 6 < higherExcess top p.2 ℓ
    · rw [endpt _ large,mul_zero]; exact dvd_zero _
    by_cases off : 0 < higherExcess top p.2 ℓ
    · cases e with
      | zero =>
        rw [pow_one]
        exact dvd_mul_of_dvd_right (gap _ off) _
      | succ e =>
        rw [pow_succ]
        exact mul_dvd_mul (ih _ e (by
          rw [Nat.succ_mul v ℓ] at far
          cases top <;> simp only [higherExcess,if_true,Bool.false_eq_true,if_false] at * <;> omega))
          (gap _ off)
    · apply dvd_mul_of_dvd_left (ih _ e ?_)
      rw [Nat.succ_mul v ℓ] at far
      cases top <;> simp only [higherExcess,if_true,Bool.false_eq_true,if_false] at * <;> omega

theorem higher_power_unit (pu : IsPrimitiveRoot u 7) (top : Bool) (ℓ : ℕ) (P : CurveO[X])
    (gap : ∀ i, 0 < higherExcess top i ℓ → curveUniform pu ∣ P.coeff i)
    (endpt : ∀ i, 6 < higherExcess top i ℓ → P.coeff i = 0)
    (unit : curveRed (P.coeff ℓ) ≠ 0) (v : ℕ) :
    IsUnit (((P.map curveMod)^v).coeff (v*ℓ)) := by
  have nz : curveRed ((P^v).coeff (v*ℓ)) ≠ 0 := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ P,coeff_mul,map_sum,Finset.sum_eq_single (v*ℓ,ℓ)]
      · rw [map_mul]; exact mul_ne_zero ih unit
      · intro p hp ne
        have eq : p.1+p.2 = (v+1)*ℓ := by simpa using hp
        rw [Nat.succ_mul] at eq
        have off : 0 < higherExcess top p.1 (v*ℓ) ∨ 0 < higherExcess top p.2 ℓ := by
          by_contra! no
          apply ne
          apply Prod.ext <;> cases top <;>
            simp only [higherExcess,if_true,Bool.false_eq_true,if_false] at no <;> omega
        rw [map_mul]
        rcases off with left|right
        · obtain ⟨b,hb⟩ := higher_power_tail pu top ℓ P gap endpt v p.1 0 (by simpa using left)
          rw [hb,pow_one,map_mul,curveUniform_red,zero_mul,zero_mul]
        · obtain ⟨b,hb⟩ := gap _ right
          rw [hb,map_mul,curveUniform_red,zero_mul,mul_zero]
      · simp [Nat.succ_mul]
  rw [←Polynomial.map_pow,coeff_map]
  apply IsUnit.map
  rw [Ne,curveRed_zero] at nz
  exact curveO_unit (le_antisymm (curveIn_bound _) (le_of_not_gt nz))

end
end A066023.Parametric
