import A066023OutputSelection

/-! Coefficient and weight bounds for subtracting the integer multiple
of the cyclotomic power. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P Q : Bi} {b w : ℕ}

theorem cyclo_power_coeff (b i : ℕ) : ((sPoly 7 ^ b).coeff i).natAbs ≤ 7^b := by
  induction b generalizing i with
  | zero =>
    rw [pow_zero,pow_zero,coeff_one]
    split <;> decide
  | succ b ih =>
    rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a j => (sPoly 7).coeff a * (sPoly 7 ^ b).coeff j)]
    apply (Int.natAbs_sum_le ..).trans
    rw [← sum_filter_of_ne (p := fun j => j < 7) (by
      intro j _ hj
      by_contra he
      rw [mark_coeff,if_neg he,zero_mul,Int.natAbs_zero] at hj
      exact hj rfl)]
    calc
      _ ≤ ((range (i+1)).filter (fun j => j < 7)).card • (7^b) := by
        apply sum_le_card_nsmul
        intro j hj
        rw [Int.natAbs_mul,mark_coeff,if_pos (mem_filter.mp hj).2,Int.natAbs_pow]
        simpa using ih (i-j)
      _ ≤ 7^b.succ := by
        rw [smul_eq_mul,pow_succ']
        apply Nat.mul_le_mul_right
        conv_rhs => rw [← card_range 7]
        exact card_le_card fun j hj => mem_range.mpr (mem_filter.mp hj).2

theorem cyclo_power_weight (b : ℕ) (c : ℤ) :
    WeightLE (c • (C (sPoly 7)^b : Bi)) (6*b+2) := by
  apply WeightLE.of_coeff
  intro j hj
  rw [coeff_smul,← map_pow,coeff_C] at hj ⊢
  split_ifs at hj ⊢ with h
  · subst j
    apply Nat.add_le_add_right (natDegree_smul_le ..) _ |>.trans
    rw [natDegree_pow,F_degree,Nat.mul_comm]
    omega
  · simp at hj

theorem cyclo_sub_height (P : Bi) (b : ℕ) (c : ℤ) :
    height (P - c • (C (sPoly 7)^b : Bi)) ≤ height P + c.natAbs * 7^b := by
  apply Finset.sup_le
  intro j _
  apply Finset.sup_le
  intro i _
  rw [coeff_sub,coeff_sub]
  apply (Int.natAbs_sub_le ..).trans
  apply Nat.add_le_add (coeff_le_height ..)
  rw [coeff_smul,coeff_smul,smul_eq_mul,Int.natAbs_mul,← map_pow,coeff_C]
  apply Nat.mul_le_mul_left
  split
  · exact cyclo_power_coeff b i
  · simp

theorem cyclo_sub_degree (h : P.natDegree ≤ w) (b : ℕ) (c : ℤ) :
    (P - c • (C (sPoly 7)^b : Bi)).natDegree ≤ w := by
  apply (natDegree_sub_le ..).trans
  apply max_le h
  apply (natDegree_smul_le ..).trans
  rw [natDegree_pow,natDegree_C,mul_zero]
  exact Nat.zero_le _

end A066023.OutputDegree

