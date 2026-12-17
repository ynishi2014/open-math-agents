import A066023WideFinish
import A066023CurveTwelfth

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

open Filter

theorem classification_degree_ten : DegreeTenClassification := by
  intro G H d sm dv
  exact classification_degree_ten_eleven (by omega) (by omega) (by omega) dv

theorem classification_degree_eleven : DegreeElevenClassification := by
  intro G H d sm dv
  exact classification_degree_ten_eleven (by omega) (by omega) (by omega) dv

theorem classify_unity_through_eleven {G H : ℚ[X]} (pos : 0 < G.natDegree)
    (deg : G.natDegree ≤ 11) (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 := by
  by_cases low : G.natDegree ≤ 9
  · exact classify_unity_through_nine pos low sm dv
  · exact classification_degree_ten_eleven (by omega) deg sm dv

theorem classify_plus_through_eleven {g f : ℚ[X]} (pos : 0 < g.natDegree)
    (deg : g.natDegree ≤ 11) (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 := by
  have d : (-g)^7-1 ∣ (-f)^7-1 := by
    obtain ⟨q,e⟩ := dv
    exact ⟨q,by linear_combination -e⟩
  rcases classify_unity_through_eleven (by simpa using pos) (by simpa using deg)
    (by simpa using sm) d with h|h|h|h
  · left; linear_combination -h
  · right; left; exact neg_inj.mp h
  · right; right; left; linear_combination -h
  · right; right; right; linear_combination -h

theorem degree_floor_twelve : DegreeFloor 12 :=
  twelve_of_eleven classification_degree_ten classification_degree_eleven

theorem curve_twelfth_from_cover (cover : PoleCover curveIntermediate) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) :=
  curve_twelfth_of_cover classification_degree_ten classification_degree_eleven cover

/-- Only the fixed locus and its geometric decomposition remain as inputs. -/
theorem curve_twelfth_from_fixed_locus
    (onCurve : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ n m : ℕ,
      (1 < n ∧ n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1) →
      MvPolynomial.aeval ![(n : ℚ), (m : ℚ)] Q = 0)
    (decompose : ∀ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 →
      PoleCover {p ∈ curveIntermediate | MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)] Q = 0}) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) :=
  curve_twelfth_of_fixed_locus classification_degree_ten classification_degree_eleven onCurve decompose


end
end A066023.Parametric
