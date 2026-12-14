import A066023OutputIntegral

/-! The low marks do not vanish at the point. A set of three marks
witnessing the divisibility must contain a high mark. -/

open Finset
namespace A066023.OutputDegree

theorem low_mark {n i : ℕ} {t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (hu : t ≤ (n:ℤ)^2 - n) (hi : i ≤ 3) :
    t - mark n i ≠ 0 ∧ |t - mark n i| ≤ (n:ℤ)^2 ∧
      (i ≠ 2 → |t - mark n i| ≤ (n:ℤ)^2 - n) := by
  have hn' : (2:ℤ) ≤ n := by exact_mod_cast hn
  interval_cases i <;> norm_num [mark, sum_range_succ, abs_le] <;> omega

theorem strict_mark_lower {n : ℕ} (hn : 2 ≤ n) :
    ((n:ℤ)^2 - n) * ((n:ℤ)^2)^2 < mark n 7 := by
  have hn' : (2:ℤ) ≤ n := by exact_mod_cast hn
  norm_num [mark, sum_range_succ]
  nlinarith [mul_nonneg (by omega : 0 ≤ (n:ℤ)-1) (by positivity : 0 ≤ (n:ℤ)^3),
    mul_nonneg (by omega : 0 ≤ (n:ℤ)-1) (by positivity : 0 ≤ (n:ℤ))]

theorem high_mark {n : ℕ} {t : ℤ} {S : Finset ℕ} (hn : 2 ≤ n) (ht : 1 < t)
    (hu : t ≤ (n:ℤ)^2 - n) (hc : S.card = 3)
    (hs : mark n 7 ∣ ∏ i ∈ S, (t - mark n i)) : ∃ i ∈ S, 4 ≤ i := by
  by_contra! h
  have hl (i) (hi : i ∈ S) := low_mark hn ht hu (show i ≤ 3 from Nat.le_of_lt_succ (h i hi))
  obtain ⟨j,hj,hj'⟩ := exists_mem_ne (show 1 < S.card by omega) 2
  have hp : (∏ i ∈ S, (t - mark n i)) ≠ 0 := prod_ne_zero_iff.mpr fun i hi => (hl i hi).1
  have hb : mark n 7 ≤ |∏ i ∈ S, (t - mark n i)| :=
    Int.le_of_dvd (abs_pos.mpr hp) (by
      rw [abs_eq_max_neg, max_def]
      split <;> simp [hs])
  apply (strict_mark_lower hn).not_ge
  apply hb.trans
  rw [abs_prod, ← mul_prod_erase _ _ hj]
  have he : (∏ i ∈ S.erase j, |t - mark n i|) ≤ ((n:ℤ)^2)^2 := by
    calc
      _ ≤ ∏ _i ∈ S.erase j, (n:ℤ)^2 := prod_le_prod (fun i _ => abs_nonneg _)
        (fun i hi => (hl i (mem_of_mem_erase hi)).2.1)
      _ = _ := by rw [prod_const, card_erase_of_mem hj, hc]
  exact mul_le_mul ((hl j hj).2.2 hj') he (prod_nonneg (fun _ _ => abs_nonneg _)) (by omega)

theorem Candidate.high {n : ℕ} {t : ℤ} (hc : Candidate n t) :
    ∃ S : Finset ℕ, S ⊆ range 7 ∧ S.card = 3 ∧ (∃ i ∈ S, 4 ≤ i) ∧
      mark n 7 ∣ ∏ i ∈ S, (t - mark n i) := by
  obtain ⟨hn,ht,hu,S,hS,hs,h⟩ := hc
  exact ⟨S,hS,hs,high_mark hn ht hu hs h,h⟩

end A066023.OutputDegree
