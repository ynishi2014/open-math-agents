import A066023HigherPair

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

theorem HigherCluster.growth_of_wide {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V)
    {n : ℕ} (top : (B.wide (W.map (algebraMap ℚ L)).roots).card ≤ n) :
    coeffGrowth V n ‖u-1‖ := by
  let P := W.map (algebraMap ℚ L)
  obtain ⟨Q,d,eq,nz,_,gr⟩ := curve_growth_prod D.pu B.origin B.scale B.scale_ne P.roots
  have same : enlargedRoots P.roots B.origin ‖B.scale‖ ‖u-1‖ = B.wide P.roots := by
    unfold enlargedRoots HigherCluster.wide curveOpen
    apply Multiset.filter_congr
    intro x _
    rw [HigherCluster.outer,norm_div,lt_div_iff₀ (curve_pi_pos D.pu)]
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

theorem HigherCluster.growth {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V)
    {n : ℕ} (bound : W.natDegree*B.group.card < 6*(n+1)) :
    coeffGrowth V n ‖u-1‖ := by
  let P := W.map (algebraMap ℚ L)
  have wide := B.wide_bound P.roots (curve_rational_roots_map W)
  have deg : P.roots.card ≤ W.natDegree := (card_roots' _).trans_eq (natDegree_map _)
  have top : (B.wide P.roots).card ≤ n := by
    have := (wide.trans (Nat.mul_le_mul_right _ deg)).trans_lt bound
    omega
  exact B.growth_of_wide rep top

def curveWeight (pu : IsPrimitiveRoot u 7) := (curveMod (curveRoot pu)-1)^4

theorem curve_weight_bound (pu : IsPrimitiveRoot u 7) (x : CurveO)
    (le : ‖curveIn x‖ ≤ ‖u-1‖^2) :
    curveWeight pu * curveMod x = 0 := by
  rw [curveWeight,←map_one curveMod,←map_sub,←map_pow,←map_mul,curveMod_zero,map_mul,map_pow,
    map_sub,map_one,norm_mul,norm_pow,←curve_pi_norm pu]
  exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ ‖u-1‖^4)).trans_eq
    (pow_add ‖u-1‖ 4 2).symm

theorem curve_weight_degree (pu : IsPrimitiveRoot u 7) {V : CurveO[X]} {n : ℕ}
    (growth : coeffGrowth V n ‖u-1‖) :
    (C (curveWeight pu)*V.map curveMod).natDegree ≤ n+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_C_mul,coeff_map]
  exact curve_weight_bound pu _ ((growth j).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le (by omega)))

theorem HigherCluster.triple_bounds {M : B.Model} (A : B.Output M) (tr : B.group.card = 3) :
    (C (curveWeight D.pu)*(B.input M).map curveMod).natDegree ≤ 5 ∧
    (C (curveWeight D.pu)*A.V.map curveMod).natDegree ≤ 14 ∧
    (g.natDegree = 8 → (C (curveWeight D.pu)*A.V.map curveMod).natDegree ≤ 13) := by
  have gr : B.Rep g M.coeff⁻¹ (B.input M) := B.input_eval M
  have high : (h-g^D.v).natDegree ≤ 3*g.natDegree := (natDegree_sub_le ..).trans
    (by rw [natDegree_pow]; exact max_le D.dh.le (Nat.mul_le_mul_right _ D.slope_le))
  have := D.hi
  refine ⟨curve_weight_degree D.pu (B.growth gr (n := 4) (by rw [tr]; omega)),
    curve_weight_degree D.pu (B.growth A.rep (n := 13) (by rw [tr]; omega)),fun d =>
    curve_weight_degree D.pu (B.growth A.rep (n := 12) (by rw [tr]; omega))⟩

end
end A066023.Parametric
