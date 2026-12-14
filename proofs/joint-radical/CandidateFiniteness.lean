import UniformCover
import A066023OutputTheorems

/-! This module needs only the statement of the joint radical bound.
The next module supplies its proof. -/
namespace A066023.Joint
open A066023.OutputDegree
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem finite_of_onCurve (h : OnCurve) :
    {z : ℕ × ℤ | Candidate z.1 z.2}.Finite := by
  obtain ⟨u, hu⟩ := uniform_cover h
  exact finite_from_cover (N := 0) (u := u) (fun n t hc _ => hu n t hc)

theorem finite_of_joint (h : JointRadicalBound) :
    {z : ℕ × ℤ | Candidate z.1 z.2}.Finite :=
  finite_of_onCurve (onCurve_of_joint h)

end A066023.Joint
