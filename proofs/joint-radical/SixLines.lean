import JointArithmetic
import Mathlib.Tactic.Linarith

/-! Specialize to η = 1/14 and absorb the fixed field cost. -/
noncomputable section
namespace A066023.Joint
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 2) ℚ

/-- The same exceptional polynomial and constant work for *all* pairs. -/
def SixLines : Prop :=
  ∃ (P : Poly) (B : ℝ), P ≠ 0 ∧
    ∀ n m : ℕ, 2 ≤ n → 2 ≤ m → aeval (point n m) P ≠ 0 →
      (1 - 1 / 14) * (7 * (Real.log n + Real.log m)) ≤
        Real.log (rad (factors n m)) + B

theorem sixLines_of_joint (h : JointRadicalBound) : SixLines := by
  obtain ⟨P, hP, hC⟩ := h (Fin 2) (1 / 14) (by norm_num)
  obtain ⟨c, hc⟩ := hC 1 (by norm_num)
  refine ⟨P, c * cost 1 ℚ, hP, ?_⟩
  intro n m hn hm hnm
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  have hneg : ∀ i, point n m i < 0 := by
    rw [Fin.forall_fin_two]
    change -(n : ℚ) ^ 7 < 0 ∧ -(m : ℚ) ^ 7 < 0
    constructor <;> exact neg_neg_of_pos (by positivity)
  have hi := hc ℚ (point n m) hnm (fun i => (hneg i).ne)
    (fun i => ((hneg i).trans zero_lt_one).ne)
  rwa [height_sum hn' hm', mean_eq_log_rad hn' hm'] at hi

/-- A proper intermediate solution, without any hypothesis on residues. -/
def Intermediate (n m : ℕ) : Prop :=
  1 < n ∧ n < m ∧ m < n ^ 3 ∧ n ^ 7 + 1 ∣ m ^ 7 + 1

theorem rad_pos (D : ℕ) : 0 < rad D :=
  Finset.prod_pos fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos

theorem rad_cancel {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hd : n ^ 7 + 1 ∣ m ^ 7 + 1) :
    rad (factors n m) = rad (n * m * (m ^ 7 + 1)) := by
  have he : (factors n m).primeFactors = (n * m * (m ^ 7 + 1)).primeFactors := by
    ext p
    unfold factors
    rw [Nat.mem_primeFactors_of_ne_zero (by positivity),
        Nat.mem_primeFactors_of_ne_zero (by positivity)]
    refine and_congr_right fun hp => ?_
    simp only [hp.dvd_mul]
    exact ⟨fun h => h.elim (fun h' => h'.imp_right (fun h'' => h''.trans hd)) Or.inr,
      fun h => h.imp_left Or.inl⟩
  unfold rad
  rw [he]

theorem log_rad_le {n m : ℕ} (s : Intermediate n m) :
    Real.log (rad (factors n m)) ≤ Real.log n + 8 * Real.log m + Real.log 2 := by
  obtain ⟨hn, hnm, _, hd⟩ := s
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  have hb : m ^ 7 + 1 ≤ 2 * m ^ 7 := by
    have : 0 < m ^ 7 := by positivity
    omega
  rw [rad_cancel hn' hm' hd]
  have hr : rad (n * m * (m ^ 7 + 1)) ≤ n * m * (2 * m ^ 7) :=
    (Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)).trans
      (Nat.mul_le_mul_left _ hb)
  calc
    _ ≤ Real.log ((n : ℝ) * m * (2 * (m : ℝ) ^ 7)) :=
      Real.log_le_log (by exact_mod_cast rad_pos _) (by exact_mod_cast hr)
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
      ring

/-- An intermediate solution off the exceptional equation has bounded input. -/
theorem small_off_curve {n m : ℕ} (s : Intermediate n m) {B : ℝ}
    (h : (1 - 1 / 14) * (7 * (Real.log n + Real.log m)) ≤
      Real.log (rad (factors n m)) + B) :
    Real.log n < B + Real.log 2 := by
  have hu : (m : ℝ) < (n : ℝ) ^ 3 := by exact_mod_cast s.2.2.1
  have hm : 0 < m := lt_trans (lt_trans Nat.zero_lt_one s.1) s.2.1
  have hl := Real.log_lt_log (by positivity) hu
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith only [hl, h, log_rad_le s]

end A066023.Joint
