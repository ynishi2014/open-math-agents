import A066023WideNonempty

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
local notation "K" => CurveResidue

structure WideOpening (B : WideCluster D) where
  t : L
  gt : 1 < ‖t‖
  small : ‖u-1‖ * ‖t‖^B.group.card < 1
  grow : 1 < ‖u-1‖ * ‖t‖^(B.group.card+1)
  empty : B.k = 0

theorem WideCluster.opening (k : B.k = 0) : Nonempty (WideOpening B) := by
  let b := B.group.card
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq ((u-1)⁻¹^2) (by omega : 0 < 2*b+1)
  have eq : ‖t‖^(2*b+1) = (‖u-1‖⁻¹)^2 := by rw [←norm_pow,e,norm_pow,norm_inv]
  have gt : 1 < ‖t‖ := by
    by_contra! small
    exact (one_lt_pow₀ ((one_lt_inv₀ (curve_pi_pos D.pu)).mpr (curve_pi_small D.pu))
      (by decide : 2 ≠ 0)).not_ge (eq ▸ pow_le_one₀ (norm_nonneg _) small)
  have prod : (‖u-1‖*‖t‖^b)*(‖u-1‖*‖t‖^(b+1)) = 1 := by
    rw [mul_mul_mul_comm,←pow_add,show b+(b+1)=2*b+1 by omega,eq,←sq,inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ (curve_pi_pos D.pu).ne')]
  have lt : ‖u-1‖*‖t‖^b < ‖u-1‖*‖t‖^(b+1) :=
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ gt (by omega)) (curve_pi_pos D.pu)
  refine ⟨⟨t,gt,?_,?_,k⟩⟩
  · by_contra! h
    exact (one_lt_mul_of_le_of_lt h (h.trans_lt lt)).ne prod.symm
  · by_contra! h
    exact ((mul_le_of_le_one_right (by positivity) h).trans_lt (lt.trans_le h)).ne prod

variable {B} (E : WideOpening B)
abbrev WideOpening.radius := B.scale*E.t

theorem WideOpening.lower : ‖B.scale‖ < ‖E.radius‖ := by
  rw [WideOpening.radius,norm_mul]; exact lt_mul_of_one_lt_right B.scale_pos E.gt

theorem WideOpening.pos : 0 < ‖E.radius‖ := B.scale_pos.trans E.lower

theorem WideOpening.ne : E.radius ≠ 0 := norm_pos_iff.mp E.pos

theorem WideOpening.upper : ‖E.radius‖ < ‖B.outer‖ := by
  apply lt_of_mul_lt_mul_right _ (curve_pi_pos D.pu).le
  rw [B.outer_eq,WideOpening.radius,norm_mul,mul_assoc]
  apply mul_lt_of_lt_one_right B.scale_pos
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ E.gt.le
    ((Nat.lt_of_lt_of_le (by decide : 0 < 2) B.two).ne')) (norm_nonneg _)).trans_lt E.small

theorem WideOpening.max_ne (n : ℕ) (hn : B.group.card+1 ≤ n) : 1 < ‖u-1‖ * ‖E.t‖^n :=
  E.grow.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ E.gt.le hn) (norm_nonneg _))

theorem WideOpening.decay {n i : ℕ} (size : n+1 = B.group.card)
    {x : CurveO} (a : ‖curveIn x‖ ≤ ‖u-1‖) (b : ‖curveIn x‖ ≤ ‖u-1‖^(i-n)) :
    ‖curveIn x‖*‖E.t‖^i < 1 := by
  by_cases le : i ≤ B.group.card
  · exact (mul_le_mul a (pow_le_pow_right₀ E.gt.le le) (by positivity) (norm_nonneg _)).trans_lt E.small
  have pos' : 1 ≤ i-n := by omega
  have nle : i ≤ B.group.card*(i-n) := by
    have h := Nat.mul_le_mul_left n pos'
    rw [←size,Nat.succ_mul]; omega
  apply (mul_le_mul b (pow_le_pow_right₀ E.gt.le nle) (by positivity) (by positivity)).trans_lt
  rw [pow_mul,←mul_pow]
  exact pow_lt_one₀ (by positivity) E.small (by omega)


end
end A066023.Parametric
