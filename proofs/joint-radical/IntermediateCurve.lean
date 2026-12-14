import SixLines
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Pull the exceptional equation back to (n, m) and include small inputs. -/
noncomputable section
namespace A066023.Joint
open MvPolynomial
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

def coords (n m : ℕ) : Fin 2 → ℚ := ![(n : ℚ), (m : ℚ)]

def flipSigns : Poly →ₐ[ℚ] Poly := bind₁ fun i => -X i

theorem flipSigns_twice (P : Poly) : flipSigns (flipSigns P) = P := by
  simp only [flipSigns, bind₁_bind₁, map_neg, bind₁_X_right, neg_neg, bind₁_X_left]
  rfl

def pull (P : Poly) : Poly := expand 7 (flipSigns P)

theorem pull_ne_zero {P : Poly} (hP : P ≠ 0) : pull P ≠ 0 := by
  intro h
  have hf : flipSigns P = 0 := expand_injective (n := 7) (by decide)
    (h.trans (map_zero _).symm)
  apply hP
  rw [← flipSigns_twice P, hf, map_zero]

theorem pull_eval (P : Poly) (n m : ℕ) :
    aeval (coords n m) (pull P) = aeval (point n m) P := by
  simp only [pull, expand, flipSigns, aeval_bind₁, map_pow, map_neg, aeval_X]
  have h : (fun i => -(coords n m i) ^ 7) = point n m := by
    funext i
    fin_cases i <;> rfl
  rw [h]

def verticals (N : ℕ) : Poly := ∏ a ∈ Finset.range N, (X 0 - C (a : ℚ))

theorem verticals_ne_zero (N : ℕ) : verticals N ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a _ ha => ?_
  have h := congrArg (aeval (fun _ : Fin 2 => (a : ℚ) + 1)) ha
  simp at h

theorem verticals_zero {n m N : ℕ} (hn : n < N) :
    aeval (coords n m) (verticals N) = 0 := by
  rw [verticals, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
  simp [coords]

/-- A single proper algebraic locus for all intermediate solutions. -/
def OnCurve : Prop := ∃ Q : Poly, Q ≠ 0 ∧
  ∀ n m : ℕ, Intermediate n m → aeval (coords n m) Q = 0

theorem onCurve_of_sixLines (h : SixLines) : OnCurve := by
  obtain ⟨P, B, hP, hB⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (B + Real.log 2))
  refine ⟨pull P * verticals N, mul_ne_zero (pull_ne_zero hP) (verticals_ne_zero N), ?_⟩
  intro n m s
  rw [map_mul, pull_eval]
  by_cases hp : aeval (point n m) P = 0
  · rw [hp, zero_mul]
  have hn : 2 ≤ n := s.1
  have hlog := small_off_curve s (hB n m hn (hn.trans s.2.1.le) hp)
  have hs := (Real.log_lt_iff_lt_exp (by positivity)).mp hlog
  have hnN : n < N := by exact_mod_cast hs.trans hN
  rw [verticals_zero hnN, mul_zero]

theorem onCurve_of_joint (h : JointRadicalBound) : OnCurve :=
  onCurve_of_sixLines (sixLines_of_joint h)

end A066023.Joint
