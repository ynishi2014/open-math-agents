import Mathlib

/-! The exceptional-curve step for H1. The positive output degree estimate
is an explicit premise. The input degree of the polynomial is unrestricted. -/

noncomputable section
open Polynomial
namespace A066023.OutputDegree

abbrev Bi := Polynomial (Polynomial ℤ)

def value (G : Bi) (n : ℕ) (t : ℤ) : ℤ :=
  G.eval₂ (evalRingHom (n : ℤ)) t

def height (G : Bi) : ℕ :=
  G.support.sup fun j => (G.coeff j).support.sup fun i => ((G.coeff j).coeff i).natAbs

def mass (G : Bi) : ℕ :=
  ∑ j ∈ G.support, ∑ i ∈ (G.coeff j).support, ((G.coeff j).coeff i).natAbs

def TotalDegreeLE (G : Bi) (u : ℕ) : Prop :=
  ∀ i j, (G.coeff j).coeff i ≠ 0 → i + j ≤ u

def mark (n : ℕ) (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, (-(n : ℤ)) ^ j

def Candidate (n : ℕ) (t : ℤ) : Prop :=
  2 ≤ n ∧ 1 < t ∧ t ≤ (n : ℤ)^2 - n ∧
    ∃ S : Finset ℕ, S ⊆ Finset.range 7 ∧ S.card = 3 ∧
      mark n 7 ∣ ∏ i ∈ S, (t - mark n i)

theorem coeff_le_height (G : Bi) (i j : ℕ) :
    ((G.coeff j).coeff i).natAbs ≤ height G := by
  by_cases hj : G.coeff j = 0
  · simp [hj]
  by_cases hi : (G.coeff j).coeff i = 0
  · simp [hi]
  unfold height
  exact le_trans (Finset.le_sup (f := fun i => ((G.coeff j).coeff i).natAbs)
    (mem_support_iff.mpr hi)) (Finset.le_sup (f := fun k =>
      (G.coeff k).support.sup fun i => ((G.coeff k).coeff i).natAbs) (mem_support_iff.mpr hj))

theorem height_pos {G : Bi} (h : G ≠ 0) : 0 < height G := by
  by_contra! hn
  apply h
  ext j i
  simpa using (coeff_le_height G i j).trans hn

theorem height_le_mass (G : Bi) : height G ≤ mass G := by
  apply Finset.sup_le
  intro j hj
  apply Finset.sup_le
  intro i hi
  exact le_trans (Finset.single_le_sum (f := fun i => ((G.coeff j).coeff i).natAbs)
    (fun _ _ => Nat.zero_le _) hi) (Finset.single_le_sum (f := fun j =>
      ∑ i ∈ (G.coeff j).support, ((G.coeff j).coeff i).natAbs) (fun _ _ => Nat.zero_le _) hj)

theorem TotalDegreeLE.output {G : Bi} {u : ℕ} (h : TotalDegreeLE G u) : G.natDegree ≤ u := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  rw [coeff_zero]
  by_contra hi
  have := h i j hi
  omega

/-- Applies also to an elimination polynomial with zero constant term. -/
theorem root_dvd_low {P : ℤ[X]} {n : ℕ} (hn : 0 < n) (h : P.eval (n : ℤ) = 0) :
    (n : ℤ) ∣ P.coeff P.natTrailingDegree := by
  have hd : X ^ P.natTrailingDegree ∣ P := X_pow_dvd_iff.mpr
    fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨Q, hq⟩ := hd
  have he : Q.IsRoot (n : ℤ) := by
    rw [hq, eval_mul, eval_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by positivity))
  have hc : P.coeff P.natTrailingDegree = Q.coeff 0 := by
    simpa only [← hq, zero_add] using coeff_X_pow_mul Q P.natTrailingDegree 0
  rw [hc]
  exact he.dvd_coeff_zero

theorem root_le_low {P : ℤ[X]} {n : ℕ} (hn : 0 < n) (hp : P ≠ 0)
    (h : P.eval (n : ℤ) = 0) : n ≤ (P.coeff P.natTrailingDegree).natAbs := by
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr (coeff_natTrailingDegree_ne_zero.mpr hp))
  simpa using Int.natAbs_dvd_natAbs.mpr (root_dvd_low hn h)

theorem zero_degree_bound {G : Bi} {n : ℕ} {t : ℤ} (hn : 0 < n)
    (hg : G ≠ 0) (hd : G.natDegree = 0) (hv : value G n t = 0) : n ≤ height G := by
  have hC := eq_C_of_natDegree_eq_zero hd
  have hp : G.coeff 0 ≠ 0 := by
    intro hz
    exact hg (hC.trans (by rw [hz, map_zero]))
  unfold value at hv
  rw [hC, eval₂_C] at hv
  exact (root_le_low hn hp hv).trans (coeff_le_height G _ 0)

def bound (d H : ℕ) : ℕ := (2*d)^(2^17*d^2) * H^(18*d)

def cutoff (u : ℕ) : ℕ := 2^18 * (u+1)^2 * (1 + Nat.clog 2 (u+1))

def Estimate (n : ℕ) (t : ℤ) : Prop :=
  ∀ G : Bi, G ≠ 0 → 0 < G.natDegree → value G n t = 0 → n ≤ bound G.natDegree (height G)

theorem bound_iff_log {n d H : ℕ} (hn : 0 < n) (hd : 0 < d) (hh : 0 < H) :
    n ≤ bound d H ↔ Real.logb 2 n ≤
      2^17 * (d : ℝ)^2 * Real.logb 2 (2*d) + 18*d * Real.logb 2 H := by
  have hb : 0 < bound d H := by unfold bound; positivity
  rw [← Nat.cast_le (α := ℝ), ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (by positivity)]
  unfold bound
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
  push_cast
  norm_num


theorem exponent_lt (u : ℕ) :
    (1 + Nat.clog 2 (u+1)) * (2^17*u^2) + u * (18*u) < cutoff u := by
  unfold cutoff
  ring_nf
  omega

theorem bound_lt_cutoff {u d H : ℕ} (hd : d ≤ u) (hh : H ≤ 2^u) :
    bound d H < 2^cutoff u := by
  have h2 : 2*d ≤ 2^(1+Nat.clog 2 (u+1)) := by
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left 2 (le_trans (by omega : d ≤ u+1) (Nat.le_pow_clog (by decide) _))
  calc
    _ ≤ (2^(1+Nat.clog 2 (u+1)))^(2^17*u^2) * (2^u)^(18*u) := by
      unfold bound
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by positivity)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))))
        ((Nat.pow_le_pow_left hh _).trans (Nat.pow_le_pow_right (by positivity)
          (Nat.mul_le_mul_left _ hd)))
    _ = 2^((1+Nat.clog 2 (u+1)) * (2^17*u^2) + u * (18*u)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (exponent_lt u)

theorem input_lt_cutoff (u : ℕ) : u < cutoff u := by
  apply lt_of_le_of_lt _ (exponent_lt u)
  nlinarith [Nat.zero_le ((1 + Nat.clog 2 (u+1)) * (2^17*u^2))]

theorem zero_degree_nonzero {n u : ℕ} {t : ℤ} {G : Bi} (hg : G ≠ 0)
    (hd : G.natDegree = 0) (hh : height G ≤ 2^u) (hn : 2^cutoff u ≤ n) :
    value G n t ≠ 0 := by
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  intro hv
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (input_lt_cutoff u)).not_ge
    (hn.trans ((zero_degree_bound hp hg hd hv).trans hh))

theorem nonzero_of_estimate {n u : ℕ} {t : ℤ} {G : Bi} (he : Estimate n t) (hg : G ≠ 0)
    (hd : G.natDegree ≤ u) (hh : height G ≤ 2^u) (hn : 2^cutoff u ≤ n) :
    value G n t ≠ 0 := by
  rcases hd0 : G.natDegree with _ | d
  · exact zero_degree_nonzero hg hd0 hh hn
  intro hv
  exact (bound_lt_cutoff hd hh).not_ge (hn.trans (he G hg (by omega) hv))

/-- Lemma (3), with the one outstanding estimate stated as a hypothesis. -/
theorem exceptional_curve_of_output
    (output : ∀ n t, Candidate n t → Estimate n t)
    {n u : ℕ} {t : ℤ} {G : Bi} (hc : Candidate n t) (hg : G ≠ 0)
    (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : (cutoff u : ℝ) ≤ Real.logb 2 n) : value G n t ≠ 0 := by
  have hp : 0 < n := lt_of_lt_of_le (by decide) hc.1
  apply nonzero_of_estimate (output n t hc) hg hd.output ((height_le_mass G).trans hm)
  rw [← Nat.cast_le (α := ℝ), ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (by positivity)]
  push_cast
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end A066023.OutputDegree
