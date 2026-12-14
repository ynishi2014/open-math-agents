import CandidateFiniteness
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-! Apply the proved theorem in OAI, including its proof dependencies. -/
namespace A066023.Joint
open A066023.OutputDegree
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem sixLines : SixLines := sixLines_of_joint jointRadicalBound

theorem intermediate_on_curve : OnCurve := onCurve_of_joint jointRadicalBound

theorem h1_finite : {z : ℕ × ℤ | Candidate z.1 z.2}.Finite :=
  finite_of_joint jointRadicalBound

end A066023.Joint
