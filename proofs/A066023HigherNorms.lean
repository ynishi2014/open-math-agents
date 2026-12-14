import A066023HigherRing

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherCluster.outer_pair (zero : D.v = 0) (pair : B.group.card = 2) (kz : B.k = 0)
    (N : DiskModel D.basePoly B.origin B.outer) :
    (B.wide D.basePoly.roots).card = 2 ∧ ‖N.coeff‖ = (‖u-1‖^2)⁻¹ := by
  obtain ⟨M⟩ := B.model
  have inner : (insideRoots D.basePoly.roots B.origin ‖B.scale‖).card = 2 := by
    rw [←M.closed,B.degree M,pair,kz]
  have inv (σ : L ≃ₐ[ℚ] L) : D.basePoly.roots.map σ = D.basePoly.roots := by
    simpa only [Polynomial.map_sub,Polynomial.map_one] using curve_rational_roots_map (g-1) σ
  have ub := B.wide_bound _ inv
  rw [pair,←(IsAlgClosed.splits _).natDegree_eq_card_roots,HigherData.basePoly,←C_1,
    natDegree_sub_C,natDegree_map,C_1] at ub
  let n := (B.wide D.basePoly.roots).card
  have top : n ≤ 3 := by have := D.hi; unfold n HigherData.basePoly; omega
  obtain ⟨k,hk⟩ := B.scale_order N
  obtain ⟨lo,hi,same⟩ := M.enlarged N D.pu B.outer_ne B.outer_eq
  rw [B.unit_input M zero,inner] at hi same
  rw [B.unit_input M zero] at lo
  have exp (j : ℕ) : ‖N.coeff‖*‖u-1‖^j = ‖u-1‖^(k+(j:ℤ)) := by
    rw [hk,zpow_add₀ (curve_pi_pos D.pu).ne',zpow_natCast]
  have anti := zpow_right_strictAnti₀ (curve_pi_pos D.pu) (curve_pi_small D.pu)
  have left : 0 ≤ k+n := anti.le_iff_ge.mp (by rw [zpow_zero,←exp]; exact lo)
  have right : k+(2:ℕ) ≤ (0:ℤ) := anti.le_iff_ge.mp
    (by rw [zpow_zero,←exp]; exact hi)
  have nc : n = 2 := by
    by_contra neq
    apply neq
    apply same
    by_cases kn : k+(n:ℤ)=0
    · left; rw [exp n,kn,zpow_zero]
    · right; rw [exp 2,show k+((2:ℕ):ℤ)=0 by omega,zpow_zero]
  refine ⟨nc,?_⟩
  rw [hk,show k = -((2:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]

abbrev HigherCluster.H (_B : HigherCluster D) := (h-1).map (algebraMap ℚ L)

theorem HigherCluster.output_large (zero : D.v = 0) :
    ∃ N : DiskModel B.H B.origin B.outer, (‖u-1‖^6)⁻¹ ≤ ‖N.coeff‖ ∧
      7 ≤ (B.wide B.H.roots).card := by
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  have low := (B.zero_degrees A zero).1
  have nz : A.V.map curveRed ≠ 0 := by intro z; rw [z,natDegree_zero] at low; omega
  have rep := B.zero_rep A zero
  obtain ⟨hn,count⟩ := B.red_count rep nz
  have ne : B.H ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr hn
  obtain ⟨L₀⟩ := disk_models ne B.origin B.scale B.scale_ne
  obtain ⟨N⟩ := disk_models ne B.origin B.outer B.outer_ne
  have pn := sub_ne_zero.mpr (D.pu.ne_one (by decide))
  have sz := (L₀.identify pn nz (by
    rw [B.link rep,←mul_assoc,←map_mul,mul_inv_cancel₀ pn,C_1,one_mul])).1
  have lb : 7 ≤ (insideRoots B.H.roots B.origin ‖B.scale‖).card := low.trans_eq count
  refine ⟨N,?_,lb.trans (B.outer_count _)⟩
  have le := (L₀.enlarged N D.pu B.outer_ne B.outer_eq).2.1
  rw [←sz] at le
  have up := le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (curve_pi_pos D.pu).le (curve_pi_small D.pu).le lb) (norm_nonneg _))
  rw [pow_succ _ 6,←mul_assoc] at up
  rw [←one_div,div_le_iff₀ (pow_pos (curve_pi_pos D.pu) _)]
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (curve_pi_pos D.pu)

end
end A066023.Parametric
