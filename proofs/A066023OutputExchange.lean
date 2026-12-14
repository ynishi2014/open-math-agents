import A066023OutputElimination

/-! Replace designated columns with columns of a fixed matrix. At each step,
the order of the determinant at zero increases by at most the order of the
fixed determinant. This is a polynomial identity over the integers. -/

noncomputable section
open Polynomial Matrix Finset
namespace A066023.OutputDegree

abbrev Sq (N : ℕ) := Matrix (Fin N) (Fin N) ℤ[X]

variable {N : ℕ}

theorem det_replace_sum (A B : Sq N) (j : Fin N) (c : Fin N → ℤ[X]) :
    (A.updateCol j (B *ᵥ c)).det = ∑ i, c i * (A.updateCol j (B.col i)).det := by
  have he : B *ᵥ c = ∑ i, c i • B.col i := by
    funext k
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [he]
  suffices h : ∀ s : Finset (Fin N), (A.updateCol j (∑ i ∈ s, c i • B.col i)).det =
      ∑ i ∈ s, c i * (A.updateCol j (B.col i)).det from h _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa using det_updateCol_smul A j (0:ℤ[X]) (0 : Fin N → ℤ[X])
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, det_updateCol_add, det_updateCol_smul, ih]

theorem exchange_one (A B : Sq N) (j : Fin N) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ∃ i, (A.updateCol j (B.col i)).det ≠ 0 ∧
      (A.updateCol j (B.col i)).det.natTrailingDegree ≤
        B.det.natTrailingDegree + A.det.natTrailingDegree := by
  let c := B.adjugate *ᵥ A.col j
  have he := det_replace_sum A B j c
  have hc : B *ᵥ c = B.det • A.col j := by
    unfold c
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hu : A.updateCol j (A.col j) = A := updateCol_eq_self A j
  rw [hc, det_updateCol_smul, hu] at he
  let k := (B.det * A.det).natTrailingDegree
  by_contra! h
  have hd : X^(k+1) ∣ B.det * A.det := by
    rw [he]
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_right
    by_cases hz : (A.updateCol j (B.col i)).det = 0
    · rw [hz]; exact dvd_zero _
    apply X_pow_dvd_iff.mpr
    intro d hd
    apply coeff_eq_zero_of_lt_natTrailingDegree
    have hk : k = B.det.natTrailingDegree + A.det.natTrailingDegree :=
      natTrailingDegree_mul hb ha
    exact lt_of_le_of_lt (Nat.le_of_lt_succ hd) (hk ▸ h i hz)
  exact (coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero hb ha))
    (X_pow_dvd_iff.mp hd k (Nat.lt_succ_self k))

theorem exchange_columns (A B : Sq N) (s : Finset (Fin N)) (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) :
    ∃ M : Sq N, M.det ≠ 0 ∧
      M.det.natTrailingDegree ≤ s.card * B.det.natTrailingDegree + A.det.natTrailingDegree ∧
      (∀ j ∈ s, ∃ i, M.col j = B.col i) ∧ (∀ j ∉ s, M.col j = A.col j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A,ha,by simp,by simp,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨M,hm,hk,h₁,h₂⟩ := ih
    obtain ⟨i,hi,hd⟩ := exchange_one M B j hm hb
    refine ⟨M.updateCol j (B.col i),hi,?_,?_,?_⟩
    · rw [card_insert_of_notMem hj, Nat.succ_mul]
      omega
    · intro l hl
      rcases mem_insert.mp hl with rfl | hs
      · exact ⟨i,by ext; simp⟩
      · have hn : l ≠ j := by rintro rfl; contradiction
        obtain ⟨p,hp⟩ := h₁ _ hs
        exact ⟨p,by rw [← hp]; funext a; exact updateCol_ne hn⟩
    · intro l hl
      simp only [mem_insert, not_or] at hl
      rw [← h₂ _ hl.2]
      funext a
      exact updateCol_ne hl.1

end A066023.OutputDegree
