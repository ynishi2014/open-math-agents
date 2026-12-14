import IntegerPullback
import A066023OutputCoverBound

/-! A fixed integral polynomial gives uniform degree and coefficient bounds. -/
noncomputable section
namespace A066023.Joint
open A066023.OutputDegree Polynomial
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem fixed_size (G : Bi) : ∃ u, TotalDegreeLE G u ∧ mass G ≤ 2 ^ u := by
  let d := G.support.sup fun j => (G.coeff j).natDegree + j
  refine ⟨max d (mass G), ?_, ?_⟩
  · intro i j hij
    have hj : G.coeff j ≠ 0 := by
      intro h
      exact hij (by simp [h])
    have hu : (G.coeff j).natDegree + j ≤ d :=
      Finset.le_sup (f := fun j => (G.coeff j).natDegree + j) (mem_support_iff.mpr hj)
    exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans
      (hu.trans (le_max_left ..))
  · exact (le_max_right ..).trans (Nat.lt_two_pow_self).le

theorem uniform_cover (h : OnCurve) : ∃ u, ∀ n t, Candidate n t → Covered n t u := by
  obtain ⟨G, hg, hv⟩ := candidate_polynomial h
  obtain ⟨u, hu, hm⟩ := fixed_size G
  exact ⟨u, fun n t hc => ⟨G, hg, hu, hm, hv n t hc⟩⟩

theorem cover_of_joint (h : JointRadicalBound) :
    ∃ u, ∀ n t, Candidate n t → Covered n t u :=
  uniform_cover (onCurve_of_joint h)

end A066023.Joint
