import A066023WidePair

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


/-- The residual possibilities for six labelled centres are all impossible. -/
theorem WideGrid.impossible {g h : ℚ[X]} {u : L} (D : WideGrid g h u) : False := by
  obtain ⟨B⟩ := D.cluster
  obtain ⟨T⟩ := B.chart
  rcases B.size with pair|tr|six
  · have cases := T.types (.inl pair)
    unfold wideTypes at cases
    have s : D.v ≤ 1 := by rcases cases with t|t <;> omega
    have k : B.k = 0 := by
      by_cases z : D.v = 0
      · exact T.zero_k z
      have := B.k_lt
      by_contra hk
      exact T.no_third pair (by omega) (by omega)
    obtain ⟨E⟩ := B.opening k
    exact E.no_pair T pair s
  · obtain ⟨E⟩ := B.opening (T.triple_zero tr).2.1
    exact E.no_triple T tr
  · exact T.no_full six

/-- Unconditional classification at input degrees ten and eleven. -/
theorem classification_degree_ten_eleven {G H : ℚ[X]} (lo : 10 ≤ G.natDegree)
    (hi : G.natDegree ≤ 11) (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 := by
  by_contra bad
  obtain ⟨u,pu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L 7
  obtain ⟨D⟩ := curve_wide_affine lo hi sm dv bad pu
  exact D.impossible


end
end A066023.Parametric
