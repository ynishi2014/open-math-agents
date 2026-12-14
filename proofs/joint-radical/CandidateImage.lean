import IntermediateCurve
import A066023OutputDegree

/-! The H1 divisibility implies the original divisibility even when
7 divides both n+1 and Φ₁₄(n). No coprimality or cancellation is needed. -/
namespace A066023.Joint
open A066023.OutputDegree Finset

theorem mark_mul (n i : ℕ) :
    ((n : ℤ) + 1) * mark n i = 1 - (-(n : ℤ)) ^ i := by
  induction i with
  | zero => simp [mark]
  | succ i ih =>
    rw [show mark n (i+1) = mark n i + (-(n : ℤ)) ^ i from sum_range_succ _ i,
      mul_add, ih, pow_succ]
    ring

theorem mark_seven (n : ℕ) :
    ((n : ℤ) + 1) * mark n 7 = (n : ℤ)^7 + 1 := by
  rw [mark_mul]
  ring

/- Expand the product at the seven marked roots. Its error has both
the geometric sum in a and the factor y+1. -/
set_option maxHeartbeats 800000 in
theorem seven_product (a y : ℤ) :
    (∑ i ∈ range 7, a^i) * (y + 1) ∣
      (∏ i ∈ range 7, (y + a^i)) - (y^7 + 1) := by
  refine ⟨y^5 + (a^5+a^3+a-1)*y^4 + (a^9+a^7+a^6-a+1)*y^3 +
    (a^12+a^10+a^8-a^7+a-1)*y^2 + (a^14-a^8+a^7-a+1)*y +
    (a^15-a^14+a^8-a^7+a-1), ?_⟩
  simp only [sum_range_succ, sum_range_zero, prod_range_succ, prod_range_zero]
  ring

theorem candidate_dvd {n : ℕ} {t y : ℤ} (h : Candidate n t)
    (hy : y + 1 = ((n : ℤ) + 1) * t) : (n : ℤ)^7 + 1 ∣ y^7 + 1 := by
  obtain ⟨S, hS, _, hd⟩ := h.2.2.2
  have hf : mark n 7 ∣ ∏ i ∈ range 7, (t - mark n i) :=
    hd.trans (prod_dvd_prod_of_subset _ _ _ hS)
  have hp : (n : ℤ)^7 + 1 ∣ ∏ i ∈ range 7, (y + (-(n : ℤ))^i) := by
    have hi (i : ℕ) : y + (-(n : ℤ))^i = ((n : ℤ)+1) * (t - mark n i) := by
      rw [mul_sub, ← hy, mark_mul]
      ring
    simp_rw [hi]
    rw [prod_mul_distrib, prod_const, card_range, ← mark_seven]
    exact mul_dvd_mul (dvd_pow (dvd_refl _) (by decide)) hf
  have hdif := seven_product (-(n : ℤ)) y
  change mark n 7 * (y + 1) ∣ _ at hdif
  rw [hy, ← mul_assoc, mul_comm (mark n 7), mark_seven] at hdif
  exact (dvd_sub_right hp).mp ((dvd_mul_right _ t).trans hdif)

theorem candidate_image {n : ℕ} {t : ℤ} (h : Candidate n t) :
    ∃ m : ℕ, Intermediate n m ∧ (m : ℤ) = ((n : ℤ)+1) * t - 1 := by
  let y := ((n : ℤ)+1) * t - 1
  have hn : (2 : ℤ) ≤ n := by exact_mod_cast h.1
  have hl : (n : ℤ) < y := by
    dsimp [y]
    nlinarith only [mul_pos (by omega : (0 : ℤ) < n+1) (sub_pos.mpr h.2.1)]
  have hu : y < (n : ℤ)^3 := by
    dsimp [y]
    nlinarith only [hn, mul_le_mul_of_nonneg_left h.2.2.1 (by omega : (0 : ℤ) ≤ n+1)]
  have he : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have hd := candidate_dvd (y := y) h (by dsimp [y]; omega)
  refine ⟨y.toNat, ⟨h.1, ?_, ?_, ?_⟩, he⟩
  · omega
  · exact_mod_cast (show (y.toNat : ℤ) < (n : ℤ)^3 by rwa [he])
  · exact_mod_cast (show (n : ℤ)^7 + 1 ∣ (y.toNat : ℤ)^7 + 1 by rwa [he])

end A066023.Joint
