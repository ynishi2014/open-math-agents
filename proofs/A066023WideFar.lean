import A066023WideCover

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

variable {r : L}

theorem WideCluster.far_count (lo : ‖B.scale‖ ≤ ‖r‖) (hi : ‖r‖ < ‖B.outer‖)
    (M : DiskModel D.basePoly B.origin r) (big : ‖u-1‖ < ‖M.coeff‖)
    (cnt : (M.poly.map curveRed).natDegree = B.group.card) :
    ((g.map (algebraMap ℚ L)-C u).roots.filter (D.far ‖r‖)).card = g.natDegree-6 := by
  have rn : r ≠ 0 := norm_pos_iff.mp (B.scale_pos.trans_le lo)
  have each (j) :
      (insideRoots (g.map (algebraMap ℚ L)-C u).roots (D.c j) ‖r‖).card = B.group.card := by
    obtain ⟨k,hk⟩ := exponent_transitive j B.main
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
    have size : ‖σ u-1‖ < ‖M.coeff‖ := by
      rw [su,←curve_pi_eq D.pu (curve_primitive_pow D.pu k)]; exact big
    have e := (M.small_shift size rn (D.shift_ne _)).1
    have same : D.basePoly-C (σ u-1) = g.map (algebraMap ℚ L)-C (σ u) := by
      rw [WideData.basePoly,map_sub,map_one,sub_sub_sub_cancel_right]
    rw [same,←M.closed,cnt,B.inside _ lo] at e
    rw [←e,←wide_rotate_fiber,←hk,WideData.c,←curve_centers_rotate D.pu D.A k σ su]
    unfold insideRoots
    rw [Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,←map_sub,iso]
  have e := B.cover lo hi (g.map (algebraMap ℚ L)-C u).roots
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at e
  rw [mul_comm] at e
  have near := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by decide : 0 < 2) B.two) e
  have a := congrArg Multiset.card (Multiset.filter_add_not (D.far ‖r‖)
    (g.map (algebraMap ℚ L)-C u).roots)
  rw [Multiset.card_add,←near,←(IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_sub_C,natDegree_map] at a
  omega

theorem WideCluster.far_diff (lo : ‖B.scale‖ ≤ ‖r‖) (hi : ‖r‖ < ‖B.outer‖)
    (M : DiskModel D.basePoly B.origin r) (big : ‖u-1‖ < ‖M.coeff‖)
    (cnt : (M.poly.map curveRed).natDegree = B.group.card)
    (empty : (insideRoots D.extra B.origin ‖r‖).card = 0) :
    ∃ j : ℕ, j ≤ 3 ∧
      (insideRoots ((h-g^j).map (algebraMap ℚ L)).roots B.origin ‖r‖).card < 4*B.group.card := by
  have many := B.far_count lo hi M big cnt
  obtain ⟨j,x,Q,le,fx,gx,eq,nq,dq,xq⟩ := D.foreign_diff
    (p := D.far ‖r‖) (by rw [many]; have := D.lo; omega)
  have lb := D.foreign_six fx gx Q nq xq
  have acc := B.account Q lo hi
  have up := Nat.mul_le_mul_left B.group.card dq
  have low := Nat.mul_le_mul_left B.group.card lb
  have two : 2 ≤ B.group.card := B.two
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (D.diff_ne j)
  rw [eq,Polynomial.map_mul] at ne
  refine ⟨j,le,?_⟩
  rw [eq,Polynomial.map_mul,roots_mul ne,insideRoots,Multiset.filter_add,Multiset.card_add,
    ←insideRoots,empty,zero_add,←insideRoots]
  omega


end
end A066023.Parametric
