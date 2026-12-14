import A066023HigherEdge

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


local notation "S" => CurveModSeven
variable {u : L}

theorem higher_row_nonzero (pu : IsPrimitiveRoot u 7) (top : Bool) (ℓ : ℕ) (P : CurveO[X])
    (gap : ∀ i, 0 < higherExcess top i ℓ → curveUniform pu ∣ P.coeff i)
    (endpt : ∀ i, 6 < higherExcess top i ℓ → P.coeff i = 0)
    (unit : curveRed (P.coeff ℓ) ≠ 0) (v : ℕ) (small : v*ℓ < 28)
    (n : F) (nn : n ≠ 0) :
    ∃ j < 7, ∑ k : Fin 4, higherFourier pu top k * (algebraMap F S n)^k.val *
      ((P.map curveMod)^v).coeff (j+7*k.val) ≠ 0 := by
  let j := v*ℓ%7
  let h : Fin 4 := ⟨v*ℓ/7,by omega⟩
  have idx : j+7*h.val = v*ℓ := Nat.mod_add_div _ _
  let e := 5-higherOrder top h
  have exact5 : e+higherOrder top h = 5 := by unfold e higherOrder; split <;> omega
  refine ⟨j,Nat.mod_lt _ (by decide),?_⟩
  intro hz
  have ez := congrArg (fun t => higherTau pu^e * t) hz
  rw [mul_zero,Finset.mul_sum,Finset.sum_eq_single h] at ez
  · rw [idx,←mul_assoc,←mul_assoc] at ez
    have un := ((isUnit_iff_ne_zero.mpr nn).map (algebraMap F S)).pow h.val
    exact higher_survive pu top h e exact5 (un.mul_left_eq_zero.mp
      ((higher_power_unit pu top ℓ P gap endpt unit v).mul_left_eq_zero.mp ez))
  · intro k _ ne
    rw [←mul_assoc,←mul_assoc]
    by_cases big : 6 ≤ e+higherOrder top k
    · rw [higher_annihilate pu top k e big,zero_mul,zero_mul]
    let d := higherOrder top h - higherOrder top k
    have far : 6*d < higherExcess top (j+7*k.val) (v*ℓ) := by
      have neq : k.val ≠ h.val := fun eq => ne (Fin.ext eq)
      unfold d higherExcess
      cases top <;> simp [higherOrder] at big exact5 ⊢ <;> omega
    have div := map_dvd curveMod (higher_power_tail pu top ℓ P gap endpt v _ d far)
    have et : curveUniform pu = curveRoot pu-1 := by
      apply curveIn_inj
      rw [curveUniform_val,map_sub,map_one,curveRoot,curveInt_val]
    rw [et,map_pow,map_sub,map_one] at div
    obtain ⟨q,hq⟩ := div
    rw [←Polynomial.map_pow,coeff_map,hq]
    have kill := higher_annihilate pu top k (e+(d+1)) (by unfold d; omega)
    rw [pow_add] at kill
    change higherTau pu^e * higherFourier pu top k * _ * (higherTau pu^(d+1)*q) = 0
    linear_combination (algebraMap F S n)^k.val*q*kill
  · simp

end
end A066023.Parametric
