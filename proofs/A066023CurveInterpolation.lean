import A066023CurveCross

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

local notation "F" => ZMod 7
local notation "R" => CurveModSeven

theorem curve_red_separate {u : L} (pu : IsPrimitiveRoot u 7)
    {i j : Fin 6} (ne : i ≠ j) :
    curveRed (curveKappa pu i) ≠ curveRed (curveKappa pu j) := by
  rw [curveKappa_red,curveKappa_red]
  intro eq
  have h : diskIndex i = diskIndex j := (algebraMap F CurveResidue).injective
    (by simpa [diskIndex] using eq)
  exact ne ((by decide : ∀ a b : Fin 6, diskIndex a = diskIndex b → a = b) i j h)

/-- The entire finite interpolation obstruction at the innermost cluster.
The two output degree bounds refer to different reductions. -/
theorem curve_interpolation_contradiction {u : L} (pu : IsPrimitiveRoot u 7)
    {S : Finset (Fin 6)} (size : S.card = 2 ∨ S.card = 3 ∨ S = Finset.univ)
    {v : ℕ} (low : v ≤ 2) {P V : CurveO[X]}
    (dp : (P.map curveRed).natDegree = S.card)
    (mono : S = Finset.univ → (P.map curveMod).Monic ∧ (P.map curveMod).natDegree = 6)
    (dv : 6*(V.map curveRed).natDegree ≤ 17*S.card)
    (d7 : 6*(V.map curveMod).natDegree ≤ 17*S.card + 30)
    (top : (V.map curveMod).natDegree ≤ 17)
    {z : Fin 6 → F} (inj : Set.InjOn z S)
    (coarse : ∀ i ∈ S, X^7-C (algebraMap F CurveResidue (z i)) ∣
      V.map curveRed - C (curveRed (curveKappa pu i)) * (P.map curveRed)^v)
    (fine : ∀ i ∈ S, X^7-C (algebraMap F R (z i)) ∣
      V.map curveMod - C (curveMod (curveKappa pu i)) * (P.map curveMod)^v) :
    False := by
  rcases size with small|full
  · have small' : S.card = 2 ∨ S.card = 3 := Or.inl small
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have pn : P.map curveRed ≠ 0 := by
      intro e
      rw [e,natDegree_zero] at dp
      omega
    have lower := curve_pair_bound (pow_ne_zero v pn)
      (by rw [natDegree_pow,dp,small]; omega)
      (curve_red_separate pu ne) (coarse i hi) (coarse j hj)
    omega
  rcases full with three|all
  · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have pn : P.map curveRed ≠ 0 := by
      intro e
      rw [e,natDegree_zero] at dp
      omega
    have lower := curve_pair_bound (pow_ne_zero v pn)
      (by rw [natDegree_pow,dp,three]; omega)
      (curve_red_separate pu ne) (coarse i hi) (coarse j hj)
    rw [natDegree_pow,dp,three] at lower
    have zero : v = 0 := by omega
    subst v
    have bound := curve_rank_two pu (P := (P.map curveMod)^0)
      (by simp) (by simp) (V := V.map curveMod) (by omega) S z fine
    omega
  · obtain ⟨m,d⟩ := mono all
    subst S
    have unit : IsUnit ((P.map curveMod)^v).leadingCoeff := by rw [(m.pow v).leadingCoeff]; simp
    by_cases two : v = 2
    · apply curve_no_square_row pu _ unit top z (fun _ _ => inj (Finset.mem_univ _) (Finset.mem_univ _))
        (fun i => fine i (Finset.mem_univ _))
      rw [m.natDegree_pow,d,two]
    · have bound := curve_rank_three pu (P := (P.map curveMod)^v)
        (by rw [m.natDegree_pow,d]; omega) unit (V := V.map curveMod) (by omega) _ z fine
      norm_num at bound

end
end A066023.Parametric
