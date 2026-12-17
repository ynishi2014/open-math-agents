import IntermediateCurve
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-! Fixed locus in the exact form needed by curve_twelfth_from_fixed_locus. -/
namespace A066023.Joint
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem intermediate_fixed_locus :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ n m : ℕ,
      (1 < n ∧ n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1) →
      MvPolynomial.aeval ![(n : ℚ), (m : ℚ)] Q = 0 := by
  obtain ⟨Q, hQ, h⟩ := onCurve_of_joint jointRadicalBound
  exact ⟨Q, hQ, fun n m hs => h n m hs⟩

end A066023.Joint
