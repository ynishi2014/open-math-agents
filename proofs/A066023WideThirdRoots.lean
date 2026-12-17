import A066023WideThird

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (T : WideChart B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem wide_root_close {x y : L} (pu : IsPrimitiveRoot u 7) (hx : x^7 = 1) (hy : y^7 = 1)
    (lt : ‖x-y‖ < ‖u-1‖) : x = y := by
  by_contra ne
  have ny : y ≠ 0 := by intro z; rw [z,zero_pow (by decide)] at hy; exact zero_ne_one hy
  have py : ‖y‖ = 1 := (pow_left_inj₀ (norm_nonneg y) zero_le_one (by decide : 7 ≠ 0)).mp
    (by rw [←norm_pow,hy,norm_one,one_pow])
  have pw : IsPrimitiveRoot (x/y) 7 := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 7)
    · apply (mem_nthRootsFinset (by decide) _).mpr; rw [div_pow,hx,hy,div_one]
    · exact (div_eq_one_iff_eq ny).not.mpr ne
  rw [curve_pi_eq pu pw,div_sub_one ny,norm_div,py,div_one] at lt
  exact lt_irrefl _ lt

theorem WideChart.third_factor (pair : B.group.card = 2) (k : B.k = 1)
    {t : CurveO} (rt : curveRed t = 0)
    (gt : aeval (B.origin+B.scale*curveIn t) g = 1) :
    ∃ Q : CurveO[X], T.M.poly = (X-C t)*Q ∧ (∀ x, curveRed x = 0 → IsUnit (Q.eval x)) ∧
      (curveMod t)^7 = 0 := by
  have e := T.M.eval t
  rw [eval_sub,eval_map_algebraMap,gt,eval_one,sub_self] at e
  have root := curveIn_inj (((mul_eq_zero.mp e.symm).resolve_left T.M.nonzero).trans (map_zero curveIn).symm)
  obtain ⟨Q,eq⟩ := dvd_iff_isRoot.mpr (show T.M.poly.IsRoot t from root)
  have h := T.third_shape pair k
  rw [eq,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,rt,C_0,sub_zero,
    show (X^3-X : K[X]) = X*(X^2-1) by ring] at h
  have red := mul_left_cancel₀ X_ne_zero h
  have un (x) (rx : curveRed x = 0) : IsUnit (Q.eval x) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←IsLocalRing.residue_eq_zero_iff]
    change curveRed _ ≠ 0
    rw [←eval₂_at_apply,←eval_map,red,rx]
    simp
  refine ⟨Q,eq,un,?_⟩
  have mem : curveIn (T.M.poly.coeff 0) ∈ ℚ⟮u⟯ := by
    have m := T.p_mem 0
    rw [WideChart.P,WideCluster.input,coeff_add,coeff_C,if_pos rfl,map_add] at m
    simpa only [add_sub_cancel_right] using sub_mem m (show curveIn (B.mu T.M) ∈ ℚ⟮u⟯ from inv_mem T.mem)
  have sm := wide_vanish_norm D.pu mem (by rw [←coeff_map,T.third_shape pair k]; simp)
  have dv : T.M.poly.coeff 0 ∣ t := by
    rw [coeff_zero_eq_eval_zero,eq,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
    obtain ⟨w,hw⟩ := (un 0 (map_zero _)).exists_right_inv
    exact ⟨-w,by rw [mul_assoc,mul_neg,hw]; ring⟩
  have le := (curveO_dvd.mp dv).trans sm
  rw [←map_pow,curveMod_zero,map_pow,norm_pow,←curve_pi_norm D.pu]
  exact (pow_le_pow_left₀ (norm_nonneg _) le 7).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le (by decide))

theorem WideChart.third_label (one : D.v = 1)
    (x : CurveO) (gx : (aeval (B.origin+B.scale*curveIn x) g)^7 = 1)
    (le : ‖curveIn (T.V.eval x)‖ ≤ ‖curveIn (T.M.poly.eval x)‖) :
    T.V.eval x = 0 := by
  let t := B.origin+B.scale*curveIn x
  have gh : (aeval t h)^7 = 1 := by
    obtain ⟨Q,eq⟩ := D.dv
    have e := congrArg (aeval t) eq
    rw [map_sub,map_pow,map_one,map_mul,map_sub,map_pow,gx,map_one,sub_self,zero_mul] at e
    exact sub_eq_zero.mp e
  have small : ‖aeval t g-1‖ < 1 := by
    obtain ⟨j,hj,e⟩ := D.pu.eq_pow_of_pow_eq_one gx
    have lt := (curve_residue_power D.pu j).le
    rw [norm_div,div_le_iff₀ (curve_pi_pos D.pu),one_mul,e] at lt
    exact lt.trans_lt (curve_pi_small D.pu)
  have r := T.M.eval x
  rw [eval_sub,eval_map_algebraMap,eval_one] at r
  have lt : ‖T.M.coeff‖*‖curveIn (T.V.eval x)‖ < 1 :=
    (mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans_lt (by rw [←norm_mul,←r]; exact small)
  have v : curveIn (T.V.eval x) = T.M.coeff⁻¹/(u-1)*(aeval t h-aeval t g) := by
    rw [T.A.rep x,WideCluster.wScale,one,pow_one,map_sub,map_pow,pow_one]
  have val : aeval t h-aeval t g = (u-1)*(T.M.coeff*curveIn (T.V.eval x)) := by
    rw [v,←mul_assoc,←mul_assoc,mul_comm (u-1) _,mul_assoc T.M.coeff (u-1),
      mul_div_cancel₀ _ (sub_ne_zero.mpr (D.pu.ne_one (by decide))),
      mul_inv_cancel₀ T.M.nonzero,one_mul]
  have e := wide_root_close D.pu gh gx (by
    rw [val,norm_mul,norm_mul]; exact mul_lt_of_lt_one_right (curve_pi_pos D.pu) lt)
  apply curveIn_inj; rw [v,e,sub_self,mul_zero,map_zero]


end
end A066023.Parametric
