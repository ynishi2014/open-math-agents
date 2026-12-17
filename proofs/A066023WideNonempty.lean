import A066023WideThirdRoots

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

theorem WideChart.third_div (pair : B.group.card = 2) (k : B.k = 1) (one : D.v = 1) :
    X^7 ∣ T.V.map curveMod := by
  obtain ⟨z,inj,rz,gz⟩ := T.third_points pair k
  have g0 := gz 0
  rw [Fin.val_zero,pow_zero] at g0
  obtain ⟨Q,eq,unit,t⟩ := T.third_factor pair k (rz 0) g0
  have eq7 (a) : (aeval (B.origin+B.scale*curveIn (z a)) g)^7 = 1 := by
    rw [gz,←pow_mul,Nat.mul_comm,pow_mul,D.pu.pow_eq_one,one_pow]
  have pure := curve_local_factor_reduction curveMod inj (P := T.P) (Q := Q)
    (c := z 0) (d := B.mu T.M) (by rw [WideChart.P,WideCluster.input,add_sub_cancel_right,eq])
    (by
      intro a; apply curveIn_inj
      rw [map_pow,map_pow,T.p_rep _,mul_pow,eq7,mul_one]
      rfl)
    (fun a => unit _ (rz a))
  rw [t,C_0,sub_zero] at pure
  rw [←pure]
  apply Polynomial.map_dvd
  apply curve_local_div inj
  intro a
  apply T.third_label one _ (eq7 _)
  apply curveO_dvd.mp
  obtain ⟨w,ew⟩ := (unit _ (rz a)).exists_right_inv
  have div := sub_dvd_eval_sub (z a) (z 0) T.V
  rw [T.at_zero (rz 0) g0,sub_zero] at div
  rw [eq,eval_mul,eval_sub,eval_X,eval_C]
  exact dvd_trans ⟨w,by rw [mul_assoc,ew,mul_one]⟩ div

include T in
theorem WideChart.no_third (pair : B.group.card = 2) (k : B.k = 1) (one : D.v = 1) : False := by
  have unit : (T.U.map curveRed).coeff 1 ≠ 0 := by
    rw [WideChart.U,one,pow_one,T.p_shape,pair,k,pow_one,T.nonunit (by omega),C_0,add_zero,
      coeff_sub,coeff_X_pow,if_neg (by decide),coeff_X_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have ord : wideOrder B.group.card T.top (0+1/7) = 1 := by rw [pair]; cases T.top <;> rfl
  have grow := B.growth T.p_rep (n := 3) (by rw [pair]; have := D.hi; omega)
  have other (j : ℕ) (hj : j < 5) (ne : j ≠ 1/7) :
      ‖curveIn (T.U.coeff (1%7+7*j))‖ ≤ ‖u-1‖^(1+1-wideOrder B.group.card T.top (0+j)) := by
    rw [WideChart.U,one,pow_one]
    apply (grow _).trans
    apply pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le
    omega
  obtain ⟨l,hl,r,big⟩ := T.force (by decide : 0 ≤ 6) (by decide : 1 < 35) unit ord (by decide) other
  rw [pair] at r
  by_cases z : l = 0
  · have small := X_pow_dvd_iff.mp (T.third_div pair k one) 1 (by decide)
    rw [coeff_map,curveMod_zero,←curve_pi_norm D.pu] at small
    rw [z] at big
    exact big.not_ge (small.trans (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le (by decide)))
  exact big.not_ge ((T.v_growth 11 (by rw [pair]; decide) _).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le (by omega)))


end
end A066023.Parametric
