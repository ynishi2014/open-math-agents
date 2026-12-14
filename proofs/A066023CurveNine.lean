import A066023NineLast

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

/-- Unconditional classification at input degree nine. -/
theorem classification_degree_nine {G H : ℚ[X]} (deg : G.natDegree = 9)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 := by
  by_contra bad
  obtain ⟨u,pu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L 7
  obtain ⟨D⟩ := curve_higher_affine (by omega) deg.le sm dv bad pu
  obtain ⟨B⟩ := D.cluster
  obtain ⟨pair,one,zero|three⟩ := B.pair_nine deg
  · exact B.no_zero_nine pair one zero
  · exact B.no_three_nine pair one three

theorem classification_degree_nine_plus {g f : ℚ[X]} (deg : g.natDegree = 9)
    (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 := by
  have d : (-g)^7-1 ∣ (-f)^7-1 := by
    obtain ⟨q,e⟩ := dv
    exact ⟨q,by linear_combination -e⟩
  rcases classification_degree_nine (by simpa using deg) (by simpa using sm) d with h|h|h|h
  · left; linear_combination -h
  · right; left; exact neg_inj.mp h
  · right; right; left; linear_combination -h
  · right; right; right; linear_combination -h

end
end A066023.Parametric
