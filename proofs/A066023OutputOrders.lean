import A066023OutputJets

/-! Cancellation of simultaneous orders, truncated at the order required
of the product. The first nonzero term of each initial form survives. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P Q : Bi} {i k l b : ℕ}

theorem first_jet_failure (h : ¬ Jet P i (k+1)) :
    ∃ j ≤ k, (¬ sPoly 7 ^ (k+1-j) ∣ (taylor (sPoly i) P).coeff j) ∧
      ∀ m < j, sPoly 7 ^ (k+1-m) ∣ (taylor (sPoly i) P).coeff m := by
  classical
  unfold Jet at h
  push Not at h
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun m hm => of_not_not (Nat.find_min h hm)⟩
  by_contra! he
  have hf := Nat.find_spec h
  rw [Nat.sub_eq_zero_of_le he, pow_zero] at hf
  exact hf (one_dvd _)

theorem jet_product_strict (hp : Jet P i k) (hp' : ¬ Jet P i (k+1))
    (hq : Jet Q i l) (hq' : ¬ Jet Q i (l+1)) : ¬ Jet (P*Q) i (k+l+1) := by
  obtain ⟨j,hj,hx,he⟩ := first_jet_failure hp'
  obtain ⟨r,hr,hy,hf⟩ := first_jet_failure hq'
  intro h
  have hd := h (j+r)
  rw [taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (taylor (sPoly i) P).coeff a * (taylor (sPoly i) Q).coeff b),
    ← sum_erase_add _ _ (mem_range.mpr (by omega : j < j+r+1))] at hd
  have ho : sPoly 7 ^ (k+l+1-(j+r)) ∣ ∑ m ∈ (range (j+r+1)).erase j,
      (taylor (sPoly i) P).coeff m * (taylor (sPoly i) Q).coeff (j+r-m) := by
    apply Finset.dvd_sum
    intro m hm
    obtain ⟨hn,hb⟩ := mem_erase.mp hm
    have := mem_range.mp hb
    rcases lt_or_gt_of_ne hn with ht | ht
    · have hu := mul_dvd_mul (he m ht) (hq (j+r-m))
      rw [← pow_add] at hu
      exact (pow_dvd_pow _ (by omega)).trans hu
    · have hu := mul_dvd_mul (hp m) (hf (j+r-m) (by omega))
      rw [← pow_add] at hu
      exact (pow_dvd_pow _ (by omega)).trans hu
  have hm := dvd_sub hd ho
  rw [add_sub_cancel_left, show j+r-j = r by omega] at hm
  obtain ⟨a,ha⟩ := hp j
  obtain ⟨c,hc⟩ := hq r
  rw [ha,hc, mul_mul_mul_comm, ← pow_add,
    show k+l+1-(j+r) = (k-j+(l-r))+1 by omega, pow_succ] at hm
  rcases F_prime.dvd_or_dvd ((mul_dvd_mul_iff_left (pow_ne_zero _ F_prime.ne_zero)).mp hm)
    with h1 | h2
  · apply hx
    rw [ha,show k+1-j = (k-j)+1 by omega, pow_succ]
    exact mul_dvd_mul_left _ h1
  · apply hy
    rw [hc,show l+1-r = (l-r)+1 by omega, pow_succ]
    exact mul_dvd_mul_left _ h2

open Classical
def cappedOrder (P : Bi) (i b : ℕ) := Nat.findGreatest (Jet P i) b

theorem cappedOrder_le (P : Bi) (i b : ℕ) : cappedOrder P i b ≤ b :=
  Nat.findGreatest_le _

theorem jet_capped (P : Bi) (i b : ℕ) : Jet P i (cappedOrder P i b) :=
  Nat.findGreatest_spec (Nat.zero_le _) (Jet.zero P i)

theorem capped_exact (h : cappedOrder P i b < b) : ¬ Jet P i (cappedOrder P i b + 1) :=
  fun he => Nat.not_succ_le_self _ (Nat.le_findGreatest h he)

theorem Jet.cancel (hpq : Jet (P*Q) i b) : Jet Q i (b - cappedOrder P i b) := by
  apply (jet_capped Q i b).mono
  by_contra! h
  exact jet_product_strict (jet_capped P i b) (capped_exact (by omega))
    (jet_capped Q i b) (capped_exact (by omega)) (hpq.mono (by omega))

end A066023.OutputDegree

