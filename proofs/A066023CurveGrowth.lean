import A066023CurveCluster

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

def coeffGrowth (Q : CurveO[X]) (n : ℕ) (p : ℝ) : Prop :=
  ∀ j, ‖curveIn (Q.coeff j)‖ ≤ p^(j-n)

private theorem grow_mul {Q : CurveO[X]} {n : ℕ} {p : ℝ}
    (pos : 0 < p) (small : p < 1) (h : coeffGrowth Q n p)
    (a b : CurveO) (m : ℕ) (le : n ≤ m) (hb : m = n → ‖curveIn b‖ ≤ p) :
    coeffGrowth ((C a+C b*X)*Q) m p := by
  intro j
  cases j with
  | zero => rw [Nat.zero_sub,pow_zero]; exact curveIn_bound _
  | succ j =>
    rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,
      map_add,map_mul,map_mul]
    apply (norm_add_le_max ..).trans
    rw [norm_mul,norm_mul]
    have mono {i k : ℕ} (e : k ≤ i) : p^i ≤ p^k := pow_le_pow_of_le_one pos.le small.le e
    apply max_le
    · exact ((mul_le_of_le_one_left (norm_nonneg _) (curveIn_bound a)).trans (h _)).trans
        (mono (by omega))
    · by_cases hm : m = n
      · by_cases lt : j < n
        · rw [Nat.sub_eq_zero_of_le (by omega : j+1 ≤ m),pow_zero]
          exact mul_le_one₀ (curveIn_bound _) (norm_nonneg _) (curveIn_bound _)
        rw [show j+1-m = (j-n)+1 by omega,pow_succ']
        exact mul_le_mul (hb hm) (h _) (norm_nonneg _) pos.le
      · exact ((mul_le_of_le_one_left (norm_nonneg _) (curveIn_bound b)).trans (h j)).trans
          (mono (by omega))

theorem curve_growth_degrees {u : L} (pu : IsPrimitiveRoot u 7)
    {Q : CurveO[X]} {n : ℕ} (h : coeffGrowth Q n ‖u-1‖) :
    (Q.map curveRed).natDegree ≤ n ∧ (Q.map curveMod).natDegree ≤ n+5 := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_map,curveRed_zero]
    exact (h j).trans_lt (pow_lt_one₀ (norm_nonneg _) (curve_pi_small pu) (by omega))
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_map,curveMod_zero,←curve_pi_norm pu]
    exact (h j).trans (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le (by omega))

/-- Normalize one affine factor so at least one coefficient is a unit.
Outside the enlarged disk its slope is bounded by the uniformizer. -/
private theorem affine_normal {u : L} (pu : IsPrimitiveRoot u 7)
    (c l r : L) (ln : l ≠ 0) :
    ∃ (a b : CurveO) (d : L),
      (∀ x : L, c + l*x - r = d * (curveIn a + curveIn b*x)) ∧
      (C a + C b*X).map curveRed ≠ 0 ∧
      (¬ ‖r-c‖ * ‖u-1‖ < ‖l‖ → ‖curveIn b‖ ≤ ‖u-1‖) := by
  have lp := norm_pos_iff.mpr ln
  by_cases near : ‖r-c‖ ≤ ‖l‖
  · have ha : ‖(c-r)/l‖ ≤ 1 := by
      rw [norm_div,div_le_iff₀ lp,one_mul,norm_sub_rev]; exact near
    refine ⟨curveInt _ ha,1,l,?_,?_,?_⟩
    · intro x
      rw [curveInt_val,map_one,one_mul,mul_add,mul_div_cancel₀ _ ln]; ring
    · rw [Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_C,
        map_one,C_1,one_mul,Polynomial.map_X,add_comm]
      exact X_add_C_ne_zero _
    · intro no
      exact (no ((mul_le_mul_of_nonneg_right near (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_right lp (curve_pi_small pu)))).elim
  · have lt := lt_of_not_ge near
    have hp : 0 < ‖c-r‖ := by rw [norm_sub_rev]; exact lp.trans lt
    have hb : ‖l/(c-r)‖ < 1 := by
      rw [norm_div,div_lt_iff₀ hp,one_mul,norm_sub_rev]; exact lt
    let b := curveInt _ hb.le
    refine ⟨1,b,c-r,?_,?_,?_⟩
    · intro x
      rw [map_one,show curveIn b = l/(c-r) from rfl,mul_add,←mul_assoc,
        mul_div_cancel₀ _ (norm_pos_iff.mp hp)]; ring
    · rw [Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_C,
        map_one,C_1,(curveRed_zero b).mpr hb,C_0,zero_mul,add_zero]
      exact one_ne_zero
    · intro no
      rw [show curveIn b = l/(c-r) from rfl,norm_div,div_le_iff₀ hp,norm_sub_rev c r,mul_comm]
      exact le_of_not_gt no

open scoped Classical

theorem curve_growth_prod {u : L} (pu : IsPrimitiveRoot u 7) (c l : L) (ln : l ≠ 0)
    (s : Multiset L) :
    ∃ (Q : CurveO[X]) (d : L), (∀ x : CurveO,
      (s.map (fun r => c+l*curveIn x-r)).prod = d * curveIn (Q.eval x)) ∧
      Q.map curveRed ≠ 0 ∧ Q.natDegree ≤ s.card ∧
      coeffGrowth Q (enlargedRoots s c ‖l‖ ‖u-1‖).card ‖u-1‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1,1,by simp,by simp,by simp,?_⟩
    intro j
    cases j with
    | zero => rw [Nat.zero_sub,pow_zero]; exact curveIn_bound _
    | succ j => rw [coeff_one,if_neg (by omega),map_zero,norm_zero]; positivity
  | @cons r s ih =>
    obtain ⟨Q,d,evalQ,nz,deg,gr⟩ := ih
    obtain ⟨a,b,k,lin,ne,hb⟩ := affine_normal pu c l r ln
    refine ⟨(C a+C b*X)*Q,k*d,?_,?_,?_,?_⟩
    · intro x
      rw [Multiset.map_cons,Multiset.prod_cons,evalQ,lin,eval_mul,eval_add,
        eval_mul,eval_C,eval_C,eval_X,map_mul,map_add,map_mul]
      ring
    · rw [Polynomial.map_mul]; exact mul_ne_zero ne nz
    · rw [Multiset.card_cons]
      have one : (C a+C b*X).natDegree ≤ 1 := by compute_degree
      exact (natDegree_mul_le ..).trans (by omega)
    · apply grow_mul (curve_pi_pos pu) (curve_pi_small pu) gr
      · by_cases e : ‖r-c‖ * ‖u-1‖ < ‖l‖ <;> simp [enlargedRoots,e]
      · intro eq
        apply hb
        intro e
        simp [enlargedRoots,e] at eq

end
end A066023.Parametric
