import A066023WideChart

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u : L} {P Q : CurveO[X]}

def wideWeight (up : Bool) (n i : ℕ) : ℕ :=
  if up then (i+5-n)/6 else (n+5-i)/6

def WideTail (u : L) (P : CurveO[X]) (up : Bool) (n : ℕ) : Prop :=
  ∀ i, ‖curveIn (P.coeff i)‖ ≤ ‖u-1‖^wideWeight up n i

theorem WideTail.mul {m n : ℕ} {up : Bool} (pu : IsPrimitiveRoot u 7)
    (a : WideTail u P up m) (b : WideTail u Q up n) : WideTail u (P*Q) up (m+n) := by
  intro i
  rw [coeff_mul,map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg _) _)
  rintro ⟨j,k⟩ h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
  change j+k = i at h
  rw [map_mul,norm_mul]
  apply (mul_le_mul (a j) (b k) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans
  rw [←pow_add]
  apply pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le
  unfold wideWeight; cases up <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem WideTail.pow {m : ℕ} {up : Bool} (pu : IsPrimitiveRoot u 7)
    (a : WideTail u P up m) (v : ℕ) : WideTail u (P^v) up (v*m) := by
  induction v with
  | zero =>
    intro i
    rw [pow_zero,coeff_one,zero_mul]
    split
    · subst i; simp [wideWeight]
    · rw [map_zero,norm_zero]; positivity
  | succ v ih => rw [pow_succ,Nat.succ_mul]; exact WideTail.mul pu ih a

theorem wide_vanish_norm (pu : IsPrimitiveRoot u 7) {x : CurveO} (mem : curveIn x ∈ ℚ⟮u⟯)
    (z : curveRed x = 0) : ‖curveIn x‖ ≤ ‖u-1‖ :=
  curve_field_gap pu mem ((curveRed_zero _).mp z)
variable {g h : ℚ[X]}
variable {D : WideGrid g h u} {B : WideCluster D} (T : WideChart B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideChart.p_high : WideTail u T.P true (B.group.card+B.k) := by
  intro i
  simp only [wideWeight,if_true]
  by_cases small : i ≤ B.group.card+B.k
  · rw [show (i+5-(B.group.card+B.k))/6 = 0 by omega,pow_zero]; exact curveIn_bound _
  by_cases mid : i ≤ B.group.card+B.k+6
  · rw [show (i+5-(B.group.card+B.k))/6 = 1 by omega,pow_one]
    apply wide_vanish_norm D.pu (T.p_mem i)
    rw [←coeff_map]
    exact coeff_eq_zero_of_natDegree_lt ((B.input_degree T.M).trans_lt (not_le.mp small))
  by_cases high : 11 < i
  · rw [coeff_eq_zero_of_natDegree_lt (T.p_degree.trans_lt high),map_zero,norm_zero]; positivity
  have d : g.natDegree*B.group.card < 6*(5+1) := by
    have := D.hi; rcases B.size with e|e|e <;> rw [e] <;> omega
  exact (B.growth T.p_rep d i).trans (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le
    (by have two : 2 ≤ B.group.card := B.two; omega))

theorem WideChart.u_high : WideTail u T.U true (D.v*(B.group.card+B.k)) :=
  WideTail.pow D.pu T.p_high _

theorem WideChart.low_base :
    ∃ (d : ℕ) (Q : K[X]), d ≤ 6 ∧ Q.coeff 0 ≠ 0 ∧ T.P.map curveRed = X^d*Q := by
  have size := B.size
  have lt := B.k_lt
  rw [T.p_shape]
  by_cases z : B.k = 0
  · rw [z,pow_zero,add_zero]
    by_cases e : T.c = 1
    · refine ⟨B.group.card,1,by omega,by simp,?_⟩
      rw [e,C_1,sub_add_cancel,mul_one]
    refine ⟨0,X^B.group.card-1+C T.c,by decide,?_,by rw [pow_zero,one_mul]⟩
    rw [coeff_add,coeff_sub,coeff_X_pow,coeff_one,coeff_C,if_neg (by omega),if_pos rfl,if_pos rfl]
    intro eq; apply e; linear_combination eq
  refine ⟨B.k,X^B.group.card-1,by omega,?_,?_⟩
  · rw [coeff_sub,coeff_X_pow,coeff_one,if_neg (by omega),if_pos rfl,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  rw [T.nonunit z,C_0,add_zero,pow_add]; ring

theorem WideChart.low :
    ∃ m : ℕ, m ≤ 18 ∧ (T.U.map curveRed).coeff m ≠ 0 ∧ WideTail u T.U false m := by
  obtain ⟨d,Q,hd,q,eq⟩ := T.low_base
  have a : WideTail u T.P false d := by
    intro i
    simp only [wideWeight,Bool.false_eq_true,if_false]
    by_cases h : i < d
    · rw [show (d+5-i)/6 = 1 by omega,pow_one]
      apply wide_vanish_norm D.pu (T.p_mem i)
      rw [←coeff_map,eq,coeff_X_pow_mul',if_neg h.not_ge]
    rw [show (d+5-i)/6 = 0 by omega,pow_zero]; exact curveIn_bound _
  refine ⟨D.v*d,Nat.mul_le_mul D.slope_le hd,?_,WideTail.pow D.pu a _⟩
  rw [WideChart.U,Polynomial.map_pow,eq,mul_pow,←pow_mul,Nat.mul_comm d,
    coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_pow,
    ←coeff_zero_eq_eval_zero]
  exact pow_ne_zero _ q


end
end A066023.Parametric
