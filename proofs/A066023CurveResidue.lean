import A066023CurveSparse

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

/-- Residue in the prime subfield. This predicate does not assert that
the full residue field of the algebraic closure is the prime field. -/
def PrimeResidue (x : L) (a : ZMod 7) : Prop :=
  ∃ n : ℤ, (n : ZMod 7) = a ∧ ‖x - n‖ < 1

variable {x y : L} {a b : ZMod 7}

theorem PrimeResidue.near (h : PrimeResidue x a) (e : ‖x-y‖ < 1) : PrimeResidue y a := by
  obtain ⟨n,hn,hx⟩ := h
  rw [norm_sub_rev] at e
  exact ⟨n,hn,(curve_ultra _ x _).trans_lt (max_lt e hx)⟩

theorem PrimeResidue.le (h : PrimeResidue x a) : ‖x‖ ≤ 1 := by
  obtain ⟨n,_,hn⟩ := h
  simpa only [sub_add_cancel] using (norm_add_le_max (x-n) (n:L)).trans
    (max_le hn.le (norm_intCast_le_one L n))

theorem PrimeResidue.unique (h : PrimeResidue x a) (e : PrimeResidue x b) : a = b := by
  obtain ⟨n,rfl,hn⟩ := h
  obtain ⟨m,rfl,hm⟩ := e
  rw [norm_sub_rev] at hn
  have lt : ‖((n-m : ℤ) : ℚ_[7])‖ < 1 := by
    rw [←PadicAlgCl.norm_extends 7,map_intCast,Int.cast_sub]
    exact (curve_ultra _ x _).trans_lt (max_lt hn hm)
  apply sub_eq_zero.mp
  rw [←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Padic.norm_intCast_lt_one_iff.mp lt

theorem PrimeResidue.add (hx : PrimeResidue x a) (hy : PrimeResidue y b) :
    PrimeResidue (x+y) (a+b) := by
  obtain ⟨n,rfl,hn⟩ := hx
  obtain ⟨m,rfl,hm⟩ := hy
  refine ⟨n+m,Int.cast_add ..,?_⟩
  rw [Int.cast_add,show x+y-(n+m:L) = (x-n)+(y-m) by ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt hn hm)

theorem PrimeResidue.sub (hx : PrimeResidue x a) (hy : PrimeResidue y b) :
    PrimeResidue (x-y) (a-b) := by
  obtain ⟨n,rfl,hn⟩ := hx
  obtain ⟨m,rfl,hm⟩ := hy
  refine ⟨n-m,Int.cast_sub ..,?_⟩
  rw [Int.cast_sub,show x-y-(n-m:L) = (x-n)+ -(y-m) by ring]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_neg]; exact max_lt hn hm

theorem PrimeResidue.mul (hx : PrimeResidue x a) (hy : PrimeResidue y b) :
    PrimeResidue (x*y) (a*b) := by
  have ly := hy.le
  obtain ⟨n,rfl,hn⟩ := hx
  obtain ⟨m,rfl,hm⟩ := hy
  refine ⟨n*m,Int.cast_mul ..,?_⟩
  rw [Int.cast_mul,show x*y-(n*m:L) = (x-n)*y+n*(y-m) by ring]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_mul,norm_mul]
  exact max_lt ((mul_le_of_le_one_right (norm_nonneg _) ly).trans_lt hn)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one L n)).trans_lt hm)

theorem curve_residue_power {u : L} (pu : IsPrimitiveRoot u 7) (n : ℕ) :
    PrimeResidue ((u^n-1)/(u-1)) n := by
  have one : PrimeResidue (1:L) 1 := ⟨1,by simp,by simp⟩
  have base : PrimeResidue u 1 := ⟨1,by simp,by simpa using curve_pi_small pu⟩
  have ne : u-1 ≠ 0 := sub_ne_zero.mpr (pu.ne_one (by decide))
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    rw [show (u^(n+1)-1)/(u-1) = u*((u^n-1)/(u-1))+1 by field_simp; ring]
    simpa using (base.mul ih).add one

theorem curve_normalized_approx {P : L[X]} {u : L} (pu : IsPrimitiveRoot u 7)
    {c : L} {R : ℝ} :
    ∃ Q : L[X], Q.natDegree ≤ (insideRoots P.roots c R).card ∧
      ∀ x : L, ‖x-c‖ ≤ R → ∀ n : ℕ, P.eval x = u^n-1 → PrimeResidue (Q.eval x) n := by
  obtain ⟨Q,dq,hq⟩ := curve_freeze P c R
  refine ⟨C ((u-1)⁻¹)*Q,(natDegree_C_mul_le ..).trans dq,?_⟩
  intro t near n eq
  have model := curve_residue_power pu n
  have le := model.le
  rw [norm_div,div_le_iff₀ (curve_pi_pos pu),one_mul] at le
  have small := hq t near _ (curve_pi_pos pu) (eq ▸ le)
  apply model.near
  rw [eval_mul,eval_C,←div_eq_inv_mul,←sub_div,norm_div,div_lt_iff₀ (curve_pi_pos pu),
    one_mul,←eq]
  exact small

end
end A066023.Parametric
