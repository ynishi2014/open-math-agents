import A066023OutputMatchConstruction
import A066023OutputCoverBound

/-! H1 output-degree bound (v = t), exceptional polynomial lemma,
and the remaining implication from an exceptional cover.
No external height inequality is used here. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {n u : ℕ} {t : ℤ} {G : Bi}

theorem cyclotomic_fourteen : cyclotomic 14 ℤ = sPoly 7 := by
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (by decide : 7 ∣ 14) (by decide)
  rw [show (14:ℕ).divisors \ (7:ℕ).divisors = {2,14} by decide,
    prod_insert (by decide),prod_singleton,cyclotomic_two] at h
  have hx : (X : ℤ[X])^7 - 1 ≠ 0 := by
    intro he
    have hh := congrArg (eval (0:ℤ)) he
    norm_num at hh
  apply mul_left_cancel₀ (show (X : ℤ[X])+1 ≠ 0 by
    intro he
    have hh := congrArg (eval (0:ℤ)) he
    norm_num at hh)
  apply mul_left_cancel₀ hx
  rw [h]
  simp only [sPoly,sum_range_succ,sum_range_zero]
  ring

theorem candidate_of_blocks {S : Finset ℕ} {p : ℕ → ℤ}
    (hn : 2 ≤ n) (ht : 1 < t) (hu : t ≤ (n:ℤ)^2-n) (hs : S ⊆ range 7) (hc : S.card = 3)
    (hp : ∀ i ∈ S, p i ∣ t - mark n i)
    (he : ∏ i ∈ S, p i = (cyclotomic 14 ℤ).eval (n : ℤ)) : Candidate n t := by
  rw [cyclotomic_fourteen] at he
  have hx : (sPoly 7).eval (n : ℤ) = mark n 7 := by
    change evalRingHom (n : ℤ) (sPoly 7) = mark n 7
    rw [sPoly,map_sum]
    simp [mark]
  rw [hx] at he
  exact ⟨hn,ht,hu,S,hs,hc,he ▸ prod_dvd_prod_of_dvd p (fun i => t - mark n i) hp⟩

theorem output_estimate (hc : Candidate n t) : Estimate n t :=
  (((build_matched hc).residual hc).pair hc).estimate (by have := hc.1; omega)

theorem first_inequality (hc : Candidate n t) (hg : G ≠ 0)
    (hd : 0 < G.natDegree) (hv : value G n t = 0) :
    Real.logb 2 n ≤ 2^17 * (G.natDegree : ℝ)^2 * Real.logb 2 (2*G.natDegree)
      + 18*G.natDegree * Real.logb 2 (height G) :=
  first_inequality_of_matched hc (build_matched hc) hg hd hv

theorem exceptional_curve (hc : Candidate n t) (hg : G ≠ 0)
    (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : (cutoff u:ℝ) ≤ Real.logb 2 n) : value G n t ≠ 0 :=
  exceptional_curve_of_matched hc (build_matched hc) hg hd hm hn

theorem exceptional_curve_explicit (hc : Candidate n t) (hg : G ≠ 0)
    (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : ((2^18 * (u+1)^2 * (1 + ⌈Real.logb 2 ((u+1:ℕ):ℝ)⌉₊) : ℕ):ℝ) ≤ Real.logb 2 n) :
    value G n t ≠ 0 := exceptional_curve hc hg hd hm (by rwa [cutoff_eq])

theorem bound_from_cover {N : ℕ}
    (cover : ∀ n t, Candidate n t → N ≤ n → Covered n t u)
    (hc : Candidate n t) : n < max N (2^cutoff u) := by
  by_contra! h
  obtain ⟨hl,hu⟩ := max_le_iff.mp h
  obtain ⟨G,hg,hd,hm,hv⟩ := cover n t hc hl
  exact exceptional_curve hc hg hd hm (cutoff_le_log hu) hv

theorem finite_from_cover {N : ℕ}
    (cover : ∀ n t, Candidate n t → N ≤ n → Covered n t u) :
    {x : ℕ × ℤ | Candidate x.1 x.2}.Finite := by
  let B := max N (2^cutoff u)
  apply ((Set.finite_Iio B).prod (Set.finite_Icc (1:ℤ) ((B:ℤ)^2))).subset
  rintro ⟨n,t⟩ hc
  change Candidate n t at hc
  have hn : n < B := bound_from_cover cover hc
  have hb : (n:ℤ)^2 ≤ (B:ℤ)^2 := by gcongr
  exact ⟨hn,hc.2.1.le,hc.2.2.1.trans ((sub_le_self _ (by positivity)).trans hb)⟩

end A066023.OutputDegree

