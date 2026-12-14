import A066023OutputElimination

/-! Reduction of the first bound to the construction of an auxiliary polynomial. -/

noncomputable section
open Polynomial
namespace A066023.OutputDegree

theorem strip_input {G : Bi} {n : ℕ} {t : ℤ} (hn : 0 < n) (hg : G ≠ 0)
    (hv : value G n t = 0) :
    ∃ P : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) ∧ P.natDegree = G.natDegree ∧
      height P ≤ height G ∧ value P n t = 0 := by
  have hf : FiniteMultiplicity (C X) G := by
    refine ⟨G.leadingCoeff.natDegree, fun h => ?_⟩
    rw [← map_pow, C_dvd_iff_dvd_coeff] at h
    have hd := natDegree_le_of_dvd (h G.natDegree) (leadingCoeff_ne_zero.mpr hg)
    rw [natDegree_X_pow, coeff_natDegree] at hd
    exact Nat.not_succ_le_self _ hd
  obtain ⟨P, he, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  rw [← map_pow] at he
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · by_contra! hc
    exact hnd ((C_dvd_iff_dvd_coeff _ _).mpr fun j => X_dvd_iff.mpr (hc j))
  · exact (congrArg natDegree he).trans (natDegree_C_mul (pow_ne_zero _ X_ne_zero)) |>.symm
  · rw [he]
    apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro i _
    have h := coeff_le_height (C (X ^ multiplicity (C X) G) * P) (i + multiplicity (C X) G) j
    rwa [coeff_C_mul, coeff_X_pow_mul] at h
  · unfold value at *
    rw [he, eval₂_mul, eval₂_C, coe_evalRingHom, eval_pow, eval_X] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (by positivity))

/-- Only a polynomial bound on the order is needed. The paper gives 40 d². -/
def Auxiliary (P : Bi) (n : ℕ) (t : ℤ) : Prop :=
  ∃ R : Bi, value R n t = 0 ∧ P.resultant R ≠ 0 ∧
    R.natDegree ≤ 8*P.natDegree ∧
    (P.resultant R).natTrailingDegree + 1 ≤ (2*P.natDegree)^12 ∧
    height R ≤ (2*P.natDegree)^(2^15*P.natDegree) * height P^10

theorem absorb_constants {d r k H J : ℕ} (hd : 0 < d) (hh : 0 < H)
    (hr : r ≤ 8*d) (hk : k + 1 ≤ (2*d)^12) (hj : J ≤ (2*d)^(2^15*d) * H^10) :
    (d+r).factorial * ((k+1)^(d+r) * (J^d * H^r)) ≤ bound d H := by
  have hsize : d+r ≤ (2*d)^5 := by
    have hu : 1 ≤ d^4 := Nat.one_le_pow _ _ hd
    nlinarith [Nat.mul_le_mul_left d hu]
  have hfac := (Nat.factorial_le_pow (d+r)).trans (Nat.pow_le_pow_left hsize (d+r))
  have hexp : 5*(d+r) + 12*(d+r) + 2^15*d*d ≤ 2^17*d^2 := by
    nlinarith
  calc
    _ ≤ ((2*d)^5)^(d+r) * (((2*d)^12)^(d+r) *
        (((2*d)^(2^15*d) * H^10)^d * H^r)) :=
      Nat.mul_le_mul hfac (Nat.mul_le_mul (Nat.pow_le_pow_left hk _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hj _)))
    _ = (2*d)^(5*(d+r) + 12*(d+r) + 2^15*d*d) * H^(10*d+r) := by
      rw [mul_pow ((2*d)^(2^15*d)) (H^10), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        pow_add (2*d) _ (2^15*d*d), pow_add (2*d) _ (12*(d+r)), pow_add H]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hexp)
      (Nat.pow_le_pow_right hh (by omega))

theorem bound_of_auxiliary {P : Bi} {n : ℕ} {t : ℤ} (hn : 0 < n)
    (hd : 0 < P.natDegree) (hv : value P n t = 0) (ha : Auxiliary P n t) :
    n ≤ bound P.natDegree (height P) := by
  obtain ⟨R, hr, he, hdR, hk, hj⟩ := ha
  have hp : P ≠ 0 := by intro h; simp [h] at hd
  exact (elimination_bound hn hd hv hr he).trans (absorb_constants hd (height_pos hp) hdR hk hj)

/-- This is the remaining construction problem, restricted to the nontrivial range. -/
def Construction (n : ℕ) (t : ℤ) : Prop :=
  ∀ P : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree → height P < n →
    value P n t = 0 → Auxiliary P n t

theorem estimate_from_normalized {n : ℕ} {t : ℤ} (hn : 0 < n)
    (hc : ∀ P : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree → height P < n →
      value P n t = 0 → n ≤ bound P.natDegree (height P)) : Estimate n t := by
  intro G hg hd hv
  obtain ⟨P, hp, he, hh, hz⟩ := strip_input hn hg hv
  have hd' : 0 < P.natDegree := he.symm ▸ hd
  suffices hs : n ≤ bound P.natDegree (height P) by
    rw [he] at hs
    exact hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
  by_cases h : height P < n
  · exact hc P hp hd' h hz
  have h' : n ≤ height P := le_of_not_gt h
  have hpos := hn.trans_le h'
  apply h'.trans
  calc
    _ = 1 * height P ^ 1 := by simp
    _ ≤ _ := Nat.mul_le_mul (by exact Nat.one_le_pow _ _ (by positivity))
      (Nat.pow_le_pow_right hpos (by omega))

theorem estimate_of_construction {n : ℕ} {t : ℤ} (hn : 0 < n)
    (hc : Construction n t) : Estimate n t :=
  estimate_from_normalized hn fun P hp hd hh hz =>
    bound_of_auxiliary hn hd hz (hc P hp hd hh hz)

theorem first_inequality_of_construction {G : Bi} {n : ℕ} {t : ℤ} (hc : Candidate n t)
    (ha : Construction n t) (hg : G ≠ 0) (hd : 0 < G.natDegree) (hv : value G n t = 0) :
    Real.logb 2 n ≤ 2^17 * (G.natDegree : ℝ)^2 * Real.logb 2 (2*G.natDegree)
      + 18*G.natDegree * Real.logb 2 (height G) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) hc.1
  exact (bound_iff_log hn hd (height_pos hg)).mp (estimate_of_construction hn ha G hg hd hv)

end A066023.OutputDegree
