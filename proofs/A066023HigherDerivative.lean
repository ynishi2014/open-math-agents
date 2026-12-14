import A066023HigherDifference

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherCluster.open_order {W : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep W m V) (nz : V.map curveRed ≠ 0) {i : Fin 6} (hi : i ∈ B.group) :
    6*rootMultiplicity (curveRed (B.point hi 0)) (V.map curveRed) ≤ W.natDegree := by
  obtain ⟨wn,_⟩ := B.red_count rep nz
  have mn : m ≠ 0 := by
    intro z
    have h := B.link rep
    rw [z,C_0,zero_mul] at h
    exact nz (by rw [Polynomial.map_injective curveIn curveIn_inj
      (h.trans (Polynomial.map_zero _).symm),Polynomial.map_zero])
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr wn
  obtain ⟨N⟩ := disk_models ne B.origin B.scale B.scale_ne
  have inside := (N.counts (inv_ne_zero mn) nz (by
    rw [B.link rep,←mul_assoc,←map_mul,inv_mul_cancel₀ mn,C_1,one_mul])).2 (B.point hi 0)
  rw [inside,B.point_eval,D.at_zero]
  exact D.open_bound i _ (fun j nj => by simpa only [D.at_zero] using B.minimum j _ nj) W

theorem HigherCluster.derivative_rep {W : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep W m V) : B.Rep (derivative W) (m*B.scale) (derivative V) := by
  have link := congrArg derivative (B.link rep)
  rw [derivative_map,derivative_C_mul,curveScale,derivative_comp,derivative_add,
    derivative_C,derivative_C_mul,derivative_X,mul_one,zero_add,derivative_map] at link
  intro x
  rw [←eval₂_at_apply,←eval_map,link,eval_mul,eval_mul,eval_C,eval_C,eval_comp,
    eval_add,eval_mul,eval_C,eval_C,eval_X,eval_map_algebraMap,mul_assoc]

theorem curve_small_nat_norm (j : ℕ) (pos : 0 < j) (small : j < 49) :
    ‖(7:L)‖ ≤ ‖(j:L)‖ := by
  have unit (n : ℕ) (nd : ¬ 7 ∣ n) : ‖(n:L)‖ = 1 := by
    apply le_antisymm (norm_natCast_le_one _ _) (le_of_not_gt fun lt => nd ?_)
    rw [←CharP.cast_eq_zero_iff CurveResidue 7,←map_natCast curveRed,curveRed_zero,map_natCast]
    exact lt
  by_cases hd : 7 ∣ j
  · obtain ⟨a,rfl⟩ := hd
    rw [Nat.cast_mul,Nat.cast_ofNat,norm_mul,unit a (by omega),mul_one]
  rw [unit j hd,curve_norm_seven]
  norm_num

theorem curve_derivative_mass {V : CurveO[X]} {d : L} {Q : CurveO[X]}
    (pos : 0 < (V.map curveRed).natDegree) (small : (V.map curveRed).natDegree < 49)
    (eq : (derivative V).map curveIn = C d * Q.map curveIn) :
    ‖(7:L)‖ ≤ ‖d‖ := by
  generalize hj : (V.map curveRed).natDegree = j at pos small
  cases j with
  | zero => omega
  | succ j =>
    have unit : ‖curveIn (V.coeff (j+1))‖ = 1 := by
      apply le_antisymm (curveIn_bound _) (le_of_not_gt fun lt => ?_)
      have e := (curveRed_zero _).mpr lt
      rw [←coeff_map,←hj,coeff_natDegree,leadingCoeff_eq_zero] at e
      rw [e,natDegree_zero] at hj
      omega
    have e := congrArg (fun P : L[X] => ‖P.coeff j‖) eq
    simp only [coeff_map,coeff_derivative,coeff_C_mul,←Nat.cast_succ,map_mul,map_natCast,
      norm_mul,unit,one_mul] at e
    exact (curve_small_nat_norm _ pos small).trans (e.le.trans
      (mul_le_of_le_one_right (norm_nonneg _) (curveIn_bound _)))

theorem HigherCluster.normalize_derivative {W : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep W m V) (pos : 0 < (V.map curveRed).natDegree)
    (small : (V.map curveRed).natDegree < 49) :
    ∃ (Q : CurveO[X]) (d : L), Q.map curveRed ≠ 0 ∧ ‖(7:L)‖ ≤ ‖d‖ ∧
      B.Rep (derivative W) (d⁻¹*(m*B.scale)) Q ∧
      ∀ z, curveIn ((derivative V).eval z) = d * curveIn (Q.eval z) := by
  have dn : (derivative V).map curveIn ≠ 0 := by
    rw [←derivative_map,Ne,derivative_eq_zero,natDegree_map_eq_of_injective curveIn_inj]
    exact ((pos.trans_le natDegree_map_le).ne')
  obtain ⟨N⟩ := disk_models dn 0 1 one_ne_zero
  have link := N.scaled
  rw [curveScale,C_0,C_1,one_mul,zero_add,comp_X] at link
  have eq (z) : curveIn ((derivative V).eval z) = N.coeff*curveIn (N.poly.eval z) := by
    simpa only [one_mul,zero_add,eval_map,eval₂_at_apply] using N.eval z
  refine ⟨N.poly,N.coeff,N.nz,curve_derivative_mass pos small link,?_,eq⟩
  intro z
  rw [mul_assoc,←B.derivative_rep rep z,eq,inv_mul_cancel_left₀ N.nonzero]

end
end A066023.Parametric
