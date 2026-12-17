import A066023WideBounded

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

include T in
theorem WideChart.triple_one (tr : B.group.card = 3) (top : T.top = true)
    (one : D.v = 1) : False := by
  have big := T.high_force tr top rfl (by rw [one,one_mul]; have := B.k_lt; omega)
  rw [tr,one,one_mul] at big
  have small := T.v_growth 16 (by rw [tr]; decide) (3+B.k+14)
  by_cases z : B.k = 0
  · rw [z] at big
    apply big.not_ge
    apply T.product_bound tr z (n := 13)
    · have le := natDegree_sub_le h (g^D.v)
      rw [natDegree_pow] at le
      have ep : D.v*g.natDegree = g.natDegree := by rw [one,one_mul]
      have := D.hi; have := D.dh; have := D.degree; omega
    · decide
    · rw [T.direct (Or.inl top) (by rw [one,tr,z]; decide)]
      apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (natDegree_mul_le ..) _)
      rw [natDegree_X_pow,T.u_red_degree,one,tr,z]; decide
  exact big.not_ge (small.trans
    (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le (by omega)))

include T in
theorem WideChart.triple_two (tr : B.group.card = 3) (top : T.top = true)
    (v : D.v = 2) (k : B.k = 0) : False := by
  have big := T.high_force tr top (m := 6) (by rw [v,tr,k]) (by decide)
  exact big.not_ge ((T.v_growth 16 (by rw [tr]; decide) 20).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le (by decide)))

theorem WideChart.triple_three (tr : B.group.card = 3) (inv : T.top = false)
    (v : D.v = 3) (k : B.k = 0) (c : T.c = 1) : False := by
  have eq : T.U.map curveRed = X^9 := by
    rw [WideChart.U,Polynomial.map_pow,T.p_shape,tr,k,v,c,pow_zero,add_zero,C_1,
      sub_add_cancel,←pow_mul]
  obtain ⟨m,_,n,low⟩ := T.low
  rw [eq,coeff_X_pow] at n
  have em : m = 9 := by split at n <;> first | contradiction | omega
  rw [em] at low
  have high := T.u_high
  rw [v,tr,k,show 3*(3+0) = 9 by decide] at high
  have unit : (T.U.map curveRed).coeff 9 ≠ 0 := by rw [eq,coeff_X_pow_self]; exact one_ne_zero
  have ord : wideOrder B.group.card T.top (1+9/7) = 1 := by rw [tr,inv]; rfl
  have check (j : ℕ) (hj : j < 5) (ne : j ≠ 9/7) :
      ‖curveIn (T.U.coeff (9%7+7*j))‖ ≤ ‖u-1‖^(1+1-wideOrder B.group.card T.top (1+j)) := by
    rw [tr,inv]
    by_cases z : j = 0
    · subst j; exact low 2
    apply (high _).trans
    apply pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le
    interval_cases j <;> first | decide | omega
  obtain ⟨l,hl,r,big⟩ := T.force (by decide : 1 ≤ 6) (by decide : 9 < 35) unit ord (by decide) check
  rw [tr] at r
  rw [show l = 2 by omega] at big
  apply big.not_ge
  apply T.product_bound tr k (n := 14)
  · have le := natDegree_sub_le h (g^D.v)
    rw [natDegree_pow] at le
    have ep : D.v*g.natDegree = 3*g.natDegree := by rw [v]
    have := D.hi; have := D.dh; have := D.degree; omega
  · decide
  · rw [T.reciprocal tr inv v k c,natDegree_X_pow]; decide

theorem WideChart.triple_zero (tr : B.group.card = 3) :
    D.v = 0 ∧ B.k = 0 ∧ T.top = true ∧ ‖u-1‖^2 < ‖curveIn (T.V.coeff 14)‖ := by
  have t := T.types (.inr tr)
  unfold wideTypes at t
  rcases t with ⟨e,_⟩|⟨_,⟨top,one|⟨k,v|v⟩⟩|⟨inv,v,m⟩⟩
  · omega
  · exact (T.triple_one tr top one).elim
  · exact ⟨v,k,top,T.high_force tr top (m := 0) (by rw [v,zero_mul]) (by decide)⟩
  · exact (T.triple_two tr top v k).elim
  · obtain ⟨k,c⟩ := of_decide_eq_true m
    exact (T.triple_three tr inv v k c).elim


end
end A066023.Parametric
