import A066023OutputBridge

/-! Quantifiers at the end of the H1 argument. The exceptional cover and the
construction of the pair are explicit hypotheses of both final results. -/

noncomputable section
open Polynomial
namespace A066023.OutputDegree

theorem cutoff_eq (u : ℕ) :
    cutoff u = 2^18 * (u+1)^2 * (1 + ⌈Real.logb 2 ((u+1:ℕ):ℝ)⌉₊) := by
  have h := Real.natCeil_logb_natCast 2 (u+1)
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  rfl

theorem cutoff_le_log {n u : ℕ} (hn : 2^cutoff u ≤ n) :
    (cutoff u:ℝ) ≤ Real.logb 2 n := by
  have h : ((2^cutoff u : ℕ):ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  push_cast at hl
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl

theorem boundary_nonzero {n : ℕ} {t : ℤ} {G : Bi} (hc : Candidate n t)
    (hg : G ≠ 0) (hd : TotalDegreeLE G 0) (hm : mass G ≤ 2^0) : value G n t ≠ 0 := by
  intro hv
  have hn : 0 < n := lt_of_lt_of_le (by decide) hc.1
  have hl := (zero_degree_bound hn hg (Nat.eq_zero_of_le_zero hd.output) hv).trans
    ((height_le_mass G).trans hm)
  rw [pow_zero] at hl
  have := hc.1
  omega

def Covered (n : ℕ) (t : ℤ) (u : ℕ) : Prop :=
  ∃ G : Bi, G ≠ 0 ∧ TotalDegreeLE G u ∧ mass G ≤ 2^u ∧ value G n t = 0

theorem bounded_of_cover {N u : ℕ}
    (build : ∀ n t, Candidate n t → BuildPair n t)
    (cover : ∀ n t, Candidate n t → N ≤ n → Covered n t u)
    {n : ℕ} {t : ℤ} (hc : Candidate n t) : n < max N (2^cutoff u) := by
  by_contra! h
  obtain ⟨hl,hu⟩ := max_le_iff.mp h
  obtain ⟨G,hg,hd,hm,hv⟩ := cover n t hc hl
  exact exceptional_curve_of_build hc (build n t hc) hg hd hm (cutoff_le_log hu) hv

theorem finite_of_cover {N u : ℕ}
    (build : ∀ n t, Candidate n t → BuildPair n t)
    (cover : ∀ n t, Candidate n t → N ≤ n → Covered n t u) :
    {x : ℕ × ℤ | Candidate x.1 x.2}.Finite := by
  let B := max N (2^cutoff u)
  apply ((Set.finite_Iio B).prod (Set.finite_Icc (1:ℤ) ((B:ℤ)^2))).subset
  rintro ⟨n,t⟩ hc
  change Candidate n t at hc
  have hn : n < B := bounded_of_cover build cover hc
  have hb : (n:ℤ)^2 ≤ (B:ℤ)^2 := by gcongr
  exact ⟨hn,hc.2.1.le,hc.2.2.1.trans ((sub_le_self _ (by positivity)).trans hb)⟩

end A066023.OutputDegree
