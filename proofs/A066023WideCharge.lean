import A066023WideExpand

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (E : WideOpening B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideOpening.cost (j : ℕ) (hj : j ≤ 2) :
    ∃ Q : ℚ[X], h-g^j = D.J*Q ∧ Q ≠ 0 ∧
      B.group.card*((Q.map (algebraMap ℚ L)).roots.filter (D.far ‖E.radius‖)).card +
      6*(insideRoots ((h-g^j).map (algebraMap ℚ L)).roots B.origin ‖E.radius‖).card ≤
      B.group.card*(2*g.natDegree+5) := by
  obtain ⟨Q,e⟩ := D.extra_div j
  have ne := D.diff_ne j
  have mn := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr ne
  rw [e] at ne
  have nq := right_ne_zero_of_mul ne
  have deg : Q.natDegree ≤ 2*g.natDegree+5 := by
    have d := natDegree_sub_le h (g^j)
    rw [e,natDegree_mul D.nz nq,natDegree_pow] at d
    have := Nat.mul_le_mul_right g.natDegree hj
    have := D.degree
    have := D.lo
    have := D.dh
    omega
  refine ⟨Q,e,nq,?_⟩
  rw [e,Polynomial.map_mul] at mn
  rw [e,Polynomial.map_mul,roots_mul mn,insideRoots,Multiset.filter_add,Multiset.card_add,
    ←insideRoots,E.no_residual,zero_add,←insideRoots,add_comm,B.account Q E.lower.le E.upper]
  exact Nat.mul_le_mul_left _ deg

variable (T : WideChart B)

theorem WideChart.exact_size {i : ℕ} (pos : 0 < i) (top : (T.V.map curveRed).natDegree = i) :
    ‖curveIn (T.V.coeff i)‖ = 1 := by
  have z : (T.V.map curveRed).coeff i ≠ 0 := by
    rw [←top]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  rw [coeff_map,Ne,curveRed_zero] at z
  exact le_antisymm (curveIn_bound _) (le_of_not_gt z)

theorem WideOpening.dominates {d : ℕ} (pos : 0 < d)
    (top : (T.V.map curveRed).natDegree = d) (i : ℕ) (hi : i < d) :
    ‖curveIn (T.V.coeff i)‖*‖E.t‖^i < ‖curveIn (T.V.coeff d)‖*‖E.t‖^d := by
  rw [T.exact_size pos top,one_mul]
  exact (mul_le_of_le_one_left (by positivity) (curveIn_bound _)).trans_lt
    (pow_lt_pow_right₀ E.gt hi)

include T in
theorem WideOpening.large_fourteen (tr : B.group.card = 3) :
    14 ≤ (insideRoots ((h-g^D.v).map (algebraMap ℚ L)).roots B.origin ‖E.radius‖).card := by
  obtain ⟨z,k,flag,big⟩ := T.triple_zero tr
  have dr := T.direct (.inl flag) (by rw [z,tr,zero_mul]; decide)
  rw [WideChart.U,z,pow_zero,Polynomial.map_one,mul_one] at dr
  have sm : ‖curveIn (T.V.coeff 14)‖ < 1 := by
    rw [←curveRed_zero,←coeff_map,dr,coeff_X_pow,if_neg (by decide)]
  obtain ⟨n,ord⟩ := curve_field_order D.pu (T.v_mem 14)
    (norm_pos_iff.mp ((pow_pos (curve_pi_pos D.pu) 2).trans big))
  have val : ‖curveIn (T.V.coeff 14)‖ = ‖u-1‖ := by
    rw [ord] at sm big
    have anti := zpow_right_strictAnti₀ (curve_pi_pos D.pu) (curve_pi_small D.pu)
    have p := anti.lt_iff_gt.mp (show ‖u-1‖^n < ‖u-1‖^(0:ℤ) by rwa [zpow_zero])
    have q := anti.lt_iff_gt.mp (show ‖u-1‖^(2:ℤ) < ‖u-1‖^n by simpa using big)
    rw [ord,show n = 1 by omega,zpow_one]
  apply E.peak (D.diff_ne D.v) (m := B.wScale T.M)
  intro i hi
  rw [E.at_rep T.A.rep,E.at_rep T.A.rep]
  change ‖curveIn (T.V.coeff i)‖*‖E.t‖^i < ‖curveIn (T.V.coeff 14)‖*‖E.t‖^14
  rw [val]
  by_cases low : i ≤ 7
  · apply lt_of_le_of_lt ((mul_le_of_le_one_left (by positivity) (curveIn_bound _)).trans
      (pow_le_pow_right₀ E.gt.le low))
    rw [show (14:ℕ) = 7+7 by decide,pow_add,←mul_assoc]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans E.gt) _) (E.max_ne 7 (by omega))
  have small := wide_vanish_norm D.pu (T.v_mem i) (by
    rw [←coeff_map,dr,coeff_X_pow,if_neg (by omega)])
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos small (pow_lt_pow_right₀ E.gt hi)
    (by positivity) (curve_pi_pos D.pu)

include T E in
theorem WideOpening.no_triple (tr : B.group.card = 3) : False := by
  obtain ⟨Q,_,_,ub⟩ := E.cost D.v ((T.triple_zero tr).1.le.trans (by decide))
  have low := E.large_fourteen T tr
  rw [tr] at ub
  have := D.hi
  omega


end
end A066023.Parametric
