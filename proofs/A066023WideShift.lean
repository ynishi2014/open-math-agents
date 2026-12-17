import A066023WideOutside

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}

theorem wide_rotate_fiber (g : ℚ[X]) (u : L) (σ : L ≃ₐ[ℚ] L) :
    (g.map (algebraMap ℚ L)-C u).roots.map σ = (g.map (algebraMap ℚ L)-C (σ u)).roots := by
  have e := (IsAlgClosed.splits (g.map (algebraMap ℚ L)-C u)).roots_map_of_injective
    (i := σ.toRingEquiv.toRingHom) σ.injective
  have eq : σ.toRingEquiv.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ L :=
    RingHom.ext (fun x => σ.commutes x)
  rw [Polynomial.map_sub,Polynomial.map_map,eq,Polynomial.map_C] at e
  exact e.symm

theorem WideData.shifted_open (M : DiskModel D.basePoly (D.c i) l)
    (big : ‖u-1‖ < ‖M.coeff‖) (ln : l ≠ 0) (j : Fin 6) :
    (curveOpen (g.map (algebraMap ℚ L)-C u).roots (D.c j) ‖l‖).card =
    (curveOpen D.basePoly.roots (D.c i) ‖l‖).card := by
  obtain ⟨k,rfl⟩ := exponent_transitive j i
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
  have size : ‖σ u-1‖ < ‖M.coeff‖ := by rw [su,←curve_pi_eq D.pu (curve_primitive_pow D.pu k)]; exact big
  have e := (M.small_shift size ln (D.shift_ne _)).2 0
  have same : D.basePoly-C (σ u-1) = g.map (algebraMap ℚ L)-C (σ u) := by
    rw [WideData.basePoly,map_sub,map_one,sub_sub_sub_cancel_right]
  rw [same,map_zero,mul_zero,add_zero] at e
  rw [←e,←wide_rotate_fiber,WideData.c,←curve_centers_rotate D.pu D.A k σ su]
  unfold curveOpen
  rw [Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def,←map_sub,iso]

theorem WideData.outside_many (M : DiskModel D.basePoly (D.c i) l)
    (big : ‖u-1‖ < ‖M.coeff‖) (ln : l ≠ 0)
    (sep : ∀ a b, a ≠ b → ‖l‖ ≤ ‖D.c a-D.c b‖) :
    4 ≤ ((g.map (algebraMap ℚ L)-C u).roots.filter (D.outside ‖l‖)).card := by
  have e := D.open_sum sep (g.map (algebraMap ℚ L)-C u).roots
  simp only [D.shifted_open M big ln,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at e
  have total := congrArg Multiset.card (Multiset.filter_add_not (D.outside ‖l‖)
    (g.map (algebraMap ℚ L)-C u).roots)
  rw [Multiset.card_add,←e,←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_sub_C,
    natDegree_map] at total
  have small := D.open_bound i _ (fun j => sep j i) (g-1)
  rw [←C_1,natDegree_sub_C,Polynomial.map_sub,Polynomial.map_C,map_one,C_1] at small
  have := D.lo
  have := D.hi
  unfold WideData.basePoly at total
  omega

theorem WideData.big_branch {b : Fin 7 → L} (B : CurveBranch u b) (hc : B.c = D.c i)
    (gt : ∀ a, aeval (b a) g = u^a.val) (M : DiskModel D.basePoly (D.c i) B.l) :
    ‖u-1‖ < ‖M.coeff‖ := by
  have hz := M.eval 0
  rw [map_zero,mul_zero,add_zero,eval_sub,eval_map_algebraMap,
    (D.center i).1,eval_one,sub_self] at hz
  have m := curveIn_inj (((mul_eq_zero.mp hz.symm).resolve_left M.nonzero).trans (map_zero curveIn).symm)
  have e := M.eval (B.x 1)
  rw [show D.c i+B.l*curveIn (B.x 1) = b 1 by rw [←hc,B.coord],eval_sub,eval_map_algebraMap,gt,eval_one,
    show (1:Fin 7).val = 1 from rfl,pow_one] at e
  have sm : curveRed (B.x 1) = 0 :=
    (curveRed_zero _).mpr ((B.close 1).trans_lt (curve_pi_small D.pu))
  rw [e,norm_mul]
  apply mul_lt_of_lt_one_right (norm_pos_iff.mpr M.nonzero)
  rw [←curveRed_zero,←eval₂_at_apply,←eval_map,sm,←map_zero curveRed,eval_map,eval₂_at_apply,m,map_zero]


end
end A066023.Parametric
