import A066023WideRing

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7



variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)
local notation "S" => CurveModSeven

theorem WideCluster.growth_of_wide {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V)
    {n : ℕ} (top : (B.wide (W.map (algebraMap ℚ L)).roots).card ≤ n) :
    coeffGrowth V n ‖u-1‖ := by
  let P := W.map (algebraMap ℚ L)
  obtain ⟨Q,d,eq,nz,_,gr⟩ := curve_growth_prod D.pu B.origin B.scale B.scale_ne P.roots
  have same : enlargedRoots P.roots B.origin ‖B.scale‖ ‖u-1‖ = B.wide P.roots := by
    unfold enlargedRoots WideCluster.wide curveOpen
    apply Multiset.filter_congr
    intro x _
    rw [WideCluster.outer,norm_div,lt_div_iff₀ (curve_pi_pos D.pu)]
  rw [same] at gr
  change (B.wide P.roots).card ≤ n at top
  let f := m*P.leadingCoeff*d
  have link : V.map curveIn = C f * Q.map curveIn := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => (n:L)) Nat.cast_injective).mono
    rintro _ ⟨a,rfl⟩
    change eval (a:L) _ = eval (a:L) _
    rw [←map_natCast curveIn,eval_map,eval₂_at_apply,rep,←eval_map_algebraMap,
      (IsAlgClosed.splits P).eval_eq_prod_roots,eq,eval_mul,eval_C,eval_map,eval₂_at_apply]
    unfold f; ring
  have coeff (i) : ‖curveIn (V.coeff i)‖ = ‖f‖ * ‖curveIn (Q.coeff i)‖ := by
    rw [←coeff_map,link,coeff_C_mul,coeff_map,norm_mul]
  have le : ‖f‖ ≤ 1 := by
    obtain ⟨j,hj⟩ : ∃ j, (Q.map curveRed).coeff j ≠ 0 := by
      by_contra! h
      exact nz (by ext j; rw [h,coeff_zero])
    rw [coeff_map,Ne,curveRed_zero] at hj
    have e := coeff j
    rw [le_antisymm (curveIn_bound _) (le_of_not_gt hj),mul_one] at e
    exact e.symm.le.trans (curveIn_bound _)
  intro j
  rw [coeff]
  exact ((mul_le_of_le_one_left (norm_nonneg _) le).trans (gr j)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le (by omega))

theorem WideCluster.growth {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V)
    {n : ℕ} (bound : W.natDegree*B.group.card < 6*(n+1)) :
    coeffGrowth V n ‖u-1‖ := by
  let P := W.map (algebraMap ℚ L)
  have wide := B.wide_bound P.roots (curve_rational_roots_map W)
  have deg : P.roots.card ≤ W.natDegree := (card_roots' _).trans_eq (natDegree_map _)
  have top : (B.wide P.roots).card ≤ n := by
    have := (wide.trans (Nat.mul_le_mul_right _ deg)).trans_lt bound
    omega
  exact B.growth_of_wide rep top



end
end A066023.Parametric
