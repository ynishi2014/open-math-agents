import A066023CurveEight

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven

theorem HigherCluster.wide_degree (P : ℚ[X]) :
    6*(B.wide (P.map (algebraMap ℚ L)).roots).card ≤ P.natDegree*B.group.card := by
  have h := B.wide_bound _ (curve_rational_roots_map P)
  rwa [←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at h

/-- The two odd degrees give separate roundings for J and (h-1)/J. -/
theorem HigherCluster.no_triple_nine (tr : B.group.card = 3) (deg : g.natDegree = 9) :
    False := by
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  by_cases high : 2 ≤ D.v
  · exact B.triple_high A tr high
  apply B.triple_small A tr (by omega)
  intro zero
  apply curve_weight_degree D.pu (n := 12)
  apply B.growth_of_wide (B.zero_rep A zero)
  obtain ⟨R,e⟩ := D.div
  have nz := D.diff_ne 0
  rw [pow_zero,e] at nz
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr nz
  rw [Polynomial.map_mul] at ne
  have ub := D.dh
  have d : (h-1).natDegree < 27 := by rw [←C_1,natDegree_sub_C]; omega
  rw [e,natDegree_mul D.nz (right_ne_zero_of_mul nz)] at d
  have x := B.wide_degree D.J
  have y := B.wide_degree R
  rw [tr] at x y
  rw [e,Polynomial.map_mul,roots_mul ne,HigherCluster.wide,curveOpen,Multiset.filter_add,
    Multiset.card_add]
  unfold HigherCluster.wide curveOpen at x y
  have := D.degree
  omega

theorem HigherCluster.pair_nine (deg : g.natDegree = 9) :
    B.group.card = 2 ∧ B.k = 1 ∧ (D.v = 0 ∨ D.v = 3) := by
  have pair : B.group.card = 2 := by
    rcases B.sizes with p|t|f
    · exact p
    · exact (B.no_triple_nine t deg).elim
    · exact (B.no_full f).elim
  have k := B.extra_bound
  rw [pair,deg] at k
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  have le := (B.w_degree A.rep).1
  rw [pair] at le
  have := D.slope_le
  have one : B.k = 1 := by
    by_contra! ne
    have z : B.k = 0 := by omega
    have low := B.small_slope A (by rw [pair,z]; omega)
    rw [pair,z] at low
    exact B.no_empty_pair (by omega) pair z
  refine ⟨pair,one,?_⟩
  by_contra! fail
  have low := B.small_slope A (by rw [pair,one]; omega)
  rw [pair,one] at low
  omega

end
end A066023.Parametric
