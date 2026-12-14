import A066023HigherOrbit

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


local notation "S" => CurveModSeven
variable {u : L}

def higherCharacter (top : Bool) (i : Fin 6) : F :=
  if top then diskIndex i else diskIndex i ^ 5

def higherOrder (top : Bool) (j : Fin 4) : ℕ :=
  if top then 4-j.val else j.val

def higherBinomial (i t : Fin 6) : F := (i.val+1).choose (t.val+1)

def higherMoment (top : Bool) (j : Fin 4) (t : Fin 6) : F :=
  ∑ i, higherCharacter top i ^ (j.val+1) * higherBinomial i t

theorem higher_vanish_character (top : Bool) (j : Fin 4) :
    ∑ i, higherCharacter top i ^ (j.val+1) = 0 :=
  (by simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]; decide : ∀ b j, ∑ i, higherCharacter b i ^ ((j:Fin 4).val+1) = 0) top j

set_option maxHeartbeats 2200000 in
theorem higher_moment_position : ∀ top j (t : Fin 6),
    (t.val : ℕ) < higherOrder top j → higherMoment top j t = 0 := by
  simp only [higherMoment,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  decide

set_option maxHeartbeats 1200000 in
theorem higher_moment_nonzero : ∀ top j (t : Fin 6),
    t.val = higherOrder top j → higherMoment top j t ≠ 0 := by
  simp only [higherMoment,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  decide

abbrev higherTau (pu : IsPrimitiveRoot u 7) := curveMod (curveRoot pu)-1

theorem higher_kappa_sum (pu : IsPrimitiveRoot u 7) (i : Fin 6) :
    curveMod (curveKappa pu i) =
      ∑ t : Fin 6, algebraMap F S (higherBinomial i t)*higherTau pu^t.val := by
  simp only [higherBinomial,curveKappa,map_sum,map_pow,higherTau,map_natCast,Fin.sum_univ_succ]
  fin_cases i <;> norm_num [Finset.sum_range_succ,Nat.choose] <;> ring

def higherFourier (pu : IsPrimitiveRoot u 7) (top : Bool) (j : Fin 4) :=
  ∑ i, algebraMap F S (higherCharacter top i ^ (j.val+1)) * curveMod (curveKappa pu i)

theorem higher_transform (pu : IsPrimitiveRoot u 7) (top : Bool) (j : Fin 4) :
    higherFourier pu top j =
      ∑ t : Fin 6, algebraMap F S (higherMoment top j t)*higherTau pu^t.val := by
  unfold higherFourier higherMoment
  simp only [higher_kappa_sum pu,Finset.mul_sum,map_sum,Finset.sum_mul,map_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem higher_annihilate (pu : IsPrimitiveRoot u 7) (top : Bool) (j : Fin 4) (e : ℕ)
    (big : 6 ≤ e+higherOrder top j) : higherTau pu^e * higherFourier pu top j = 0 := by
  rw [higher_transform,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro t _
  by_cases lt : t.val < higherOrder top j
  · rw [higher_moment_position top j t lt,map_zero,zero_mul,mul_zero]
  rw [mul_left_comm,←pow_add,show higherTau pu^(e+t.val) = 0 from
    (curve_nil_index pu _).mpr (by omega),mul_zero]

theorem higher_survive (pu : IsPrimitiveRoot u 7) (top : Bool) (j : Fin 4) (e : ℕ)
    (exactly : e+higherOrder top j = 5) : higherTau pu^e * higherFourier pu top j ≠ 0 := by
  let r : Fin 6 := ⟨higherOrder top j,by omega⟩
  rw [higher_transform,Finset.mul_sum,Finset.sum_eq_single r]
  · rw [mul_left_comm,←pow_add]
    apply ((isUnit_iff_ne_zero.mpr (higher_moment_nonzero top j r rfl)).map
      (algebraMap F S)).mul_right_eq_zero.not.mpr
    exact (curve_nil_index pu _).not.mpr (by change ¬ 6 ≤ e+higherOrder top j; omega)
  · intro t _ ne
    by_cases lt : t.val < higherOrder top j
    · rw [higher_moment_position top j t lt,map_zero,zero_mul,mul_zero]
    have diff : t.val ≠ higherOrder top j := fun h => ne (Fin.ext h)
    rw [mul_left_comm,←pow_add,show higherTau pu^(e+t.val) = 0 from
      (curve_nil_index pu _).mpr (by omega),mul_zero]
  · simp

end
end A066023.Parametric
