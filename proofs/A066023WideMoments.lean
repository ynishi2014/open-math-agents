import A066023WideUnit

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


local notation "S" => CurveModSeven

def wideOrder (b : ℕ) (top : Bool) (p : ℕ) :=
  if top then b-1-p%b else (p+b-1)%b

def widePower (b : ℕ) (top : Bool) (p : ℕ) :=
  ∑ i ∈ wideIndices b, higherCharacter top i ^ p

def wideMoment (b : ℕ) (top : Bool) (p : ℕ) (t : Fin 6) :=
  ∑ i ∈ wideIndices b, higherCharacter top i ^ p * higherBinomial i t

variable {b p : ℕ}

set_option maxHeartbeats 4000000 in
theorem wide_power_table (hb : b = 2 ∨ b = 3 ∨ b = 6) (top : Bool) (hp : p < 11) :
    widePower b top p = 0 ↔ p%b ≠ 0 := by
  have table : ∀ t : Bool, ∀ a : Fin 11, widePower b t a.val = 0 ↔ a.val%b ≠ 0 := by
    simp only [widePower,wideIndices,Finset.sum_filter,Fin.sum_univ_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rcases hb with rfl|rfl|rfl <;> decide +kernel
  exact table top ⟨p,hp⟩

set_option maxHeartbeats 6000000 in
theorem wide_moment_table (hb : b = 2 ∨ b = 3 ∨ b = 6) (top : Bool) (hp : p < 11) (t : Fin 6) :
    (t.val < wideOrder b top p → wideMoment b top p t = 0) ∧
    (t.val = wideOrder b top p → wideMoment b top p t ≠ 0) := by
  have table : ∀ f : Bool, ∀ a : Fin 11, ∀ j : Fin 6,
      (j.val < wideOrder b f a.val → wideMoment b f a.val j = 0) ∧
      (j.val = wideOrder b f a.val → wideMoment b f a.val j ≠ 0) := by
    simp only [wideMoment,wideIndices,Finset.sum_filter,Fin.sum_univ_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rcases hb with rfl|rfl|rfl <;> decide +kernel
  exact table top ⟨p,hp⟩ t

variable {u : L}

def wideFourier (pu : IsPrimitiveRoot u 7) (b : ℕ) (top : Bool) (p : ℕ) :=
  ∑ i ∈ wideIndices b, algebraMap F S (higherCharacter top i ^ p)*curveMod (curveKappa pu i)

theorem wide_transform (pu : IsPrimitiveRoot u 7) (b : ℕ) (top : Bool) (p : ℕ) :
    wideFourier pu b top p = ∑ t : Fin 6, algebraMap F S (wideMoment b top p t)*higherTau pu^t.val := by
  unfold wideFourier wideMoment
  simp only [higher_kappa_sum pu,Finset.mul_sum,map_sum,Finset.sum_mul,map_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem wide_annihilate (pu : IsPrimitiveRoot u 7) (hb : b = 2 ∨ b = 3 ∨ b = 6)
    (top : Bool) (hp : p < 11) (e : ℕ) (big : 6 ≤ e+wideOrder b top p) :
    higherTau pu^e * wideFourier pu b top p = 0 := by
  rw [wide_transform,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro t _
  by_cases lt : t.val < wideOrder b top p
  · rw [(wide_moment_table hb top hp t).1 lt,map_zero,zero_mul,mul_zero]
  rw [mul_left_comm,←pow_add,show higherTau pu^(e+t.val) = 0 from
    (curve_nil_index pu _).mpr (by omega),mul_zero]

theorem wide_survive (pu : IsPrimitiveRoot u 7) (hb : b = 2 ∨ b = 3 ∨ b = 6)
    (top : Bool) (hp : p < 11) (e : ℕ) (exactly : e+wideOrder b top p = 5) :
    higherTau pu^e * wideFourier pu b top p ≠ 0 := by
  let r : Fin 6 := ⟨wideOrder b top p,by omega⟩
  rw [wide_transform,Finset.mul_sum,Finset.sum_eq_single r]
  · rw [mul_left_comm,←pow_add]
    apply ((isUnit_iff_ne_zero.mpr ((wide_moment_table hb top hp r).2 rfl)).map
      (algebraMap F S)).mul_right_eq_zero.not.mpr
    exact (curve_nil_index pu _).not.mpr (by change ¬ 6 ≤ e+wideOrder b top p; omega)
  · intro t _ ne
    by_cases lt : t.val < wideOrder b top p
    · rw [(wide_moment_table hb top hp t).1 lt,map_zero,zero_mul,mul_zero]
    have diff : t.val ≠ wideOrder b top p := fun h => ne (Fin.ext h)
    rw [mul_left_comm,←pow_add,show higherTau pu^(e+t.val) = 0 from
      (curve_nil_index pu _).mpr (by omega),mul_zero]
  · simp


end
end A066023.Parametric
