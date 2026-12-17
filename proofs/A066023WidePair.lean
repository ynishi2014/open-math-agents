import A066023WidePairBudget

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

variable (T : WideChart B)

theorem WideOpening.error_bound (N : DiskModel D.basePoly B.origin E.radius)
    (pair : B.group.card = 2) (s : D.v ≤ 1) (m : ℕ) (le : m ≤ 2-D.v) :
    ‖B.wScale T.M‖ * ‖N.coeff‖^m < ‖E.t‖^(7+D.v*2) := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (E.growth_size T.M N) le)
    (norm_nonneg _))
  rw [WideCluster.wScale,E.base_size T.M N,pair]
  rcases Nat.eq_zero_or_pos D.v with z|p
  · rw [z,pow_zero,one_div,norm_inv,B.unit_input T.M z,one_mul,Nat.sub_zero,
      zero_mul,add_zero,inv_mul_lt_iff₀ (curve_pi_pos D.pu),←pow_mul,
      pow_add ‖E.t‖ 3 (2*2),←mul_assoc]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans E.gt) _) (E.max_ne 3 (by omega))
  · rw [show D.v = 1 by omega,pow_one,norm_div,norm_inv,show 2-1=1 by decide,pow_one,
      div_mul_eq_mul_div,←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr T.M.nonzero),one_mul,
      div_lt_iff₀ (curve_pi_pos D.pu),mul_comm _ ‖u-1‖,show (7+1*2 : ℕ) = 7+2 by decide,
      pow_add,←mul_assoc]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans E.gt) _) (E.max_ne 7 (by omega))

include T in
theorem WideOpening.pair_inside (pair : B.group.card = 2) (s : D.v ≤ 1)
    (j : ℕ) (le : j ≤ 2-D.v) :
    7+D.v*2 ≤ (insideRoots ((h-g^j).map (algebraMap ℚ L)).roots B.origin ‖E.radius‖).card := by
  have top : (T.V.map curveRed).natDegree = 7+D.v*2 := by
    have ne : T.U.map curveRed ≠ 0 := by
      rw [WideChart.U,Polynomial.map_pow]
      exact pow_ne_zero _ (B.input_ne T.M)
    rw [T.direct (.inr pair) (by rw [pair,E.empty]; omega),
      natDegree_mul (pow_ne_zero _ X_ne_zero) ne,natDegree_X_pow,T.u_red_degree,pair,E.empty,
      add_zero]
  have pos : 0 < 7+D.v*2 := by omega
  obtain ⟨N⟩ := disk_models D.base_ne B.origin E.radius E.ne
  apply E.compare T.A.rep (D.diff_ne j) (E.dominates T pos top)
  intro i
  rw [show h-g^D.v-(h-g^j) = g^j-g^D.v by ring,E.at_sub,T.exact_size pos top,one_mul]
  exact wide_sub_small
    ((E.input_power N (E.growth_size T.M N) _ j i).trans_lt (E.error_bound T N pair s j le))
    ((E.input_power N (E.growth_size T.M N) _ D.v i).trans_lt
      (E.error_bound T N pair s D.v (by omega)))

include T E in
theorem WideOpening.no_pair (pair : B.group.card = 2) (s : D.v ≤ 1) : False := by
  have ub := E.pair_cost pair s
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.val_zero,
    Fin.val_succ,zero_add,show (1+1:ℕ)=2 by decide] at ub
  have a := E.pair_inside T pair s 0 (by omega)
  have b := E.pair_inside T pair s 1 (by omega)
  have := D.lo
  by_cases z : D.v = 0
  · have c := E.pair_inside T pair s 2 (by omega)
    omega
  · omega


end
end A066023.Parametric
