import A066023HigherUnit

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u c l r : L} {P : L[X]}

private theorem higher_mass_interval (c : L) (s : Multiset L) {a b p : ℝ}
    (pos : 0 < a) (pp : 0 < p) (rel : a*p = b) (lt : p < 1) :
    curveMass s c a*p^(curveOpen s c a).card ≤ curveMass s c b ∧
    curveMass s c b ≤ curveMass s c a*p^(insideRoots s c b).card ∧
    (curveMass s c a*p^(curveOpen s c a).card = curveMass s c b ∨
      curveMass s c b = curveMass s c a*p^(insideRoots s c b).card →
      (curveOpen s c a).card = (insideRoots s c b).card) := by
  have bp := (mul_pos pos pp).trans_eq rel
  have bl : b < a := rel ▸ mul_lt_of_lt_one_right pos lt
  have nz (s : Multiset L) : 0 < curveMass s c a := by
    induction s using Multiset.induction_on with
    | empty => simp [curveMass]
    | @cons t s ih =>
      rw [curveMass,Multiset.map_cons,Multiset.prod_cons]
      exact mul_pos (pos.trans_le (le_max_left _ _)) ih
  induction s using Multiset.induction_on with
  | empty => simp [curveMass,curveOpen,insideRoots]
  | @cons t s ih =>
    obtain ⟨low,up,same⟩ := ih
    have prod (x : ℝ) : curveMass (t ::ₘ s) c x = max x ‖t-c‖ * curveMass s c x := by
      rw [curveMass,Multiset.map_cons,Multiset.prod_cons,norm_sub_rev]
      rfl
    rw [prod,prod]
    by_cases h : ‖t-c‖ ≤ b
    · have near : ‖t-c‖ < a := h.trans_lt bl
      simp only [curveOpen,insideRoots,Multiset.filter_cons,if_pos near,if_pos h,
        Multiset.singleton_add,Multiset.card_cons,max_eq_left near.le,max_eq_left h,pow_succ',
        show ∀ x y : ℝ, a*x*(p*y) = b*(x*y) by intros; rw [←rel]; ring]
      exact ⟨mul_le_mul_of_nonneg_left low bp.le,mul_le_mul_of_nonneg_left up bp.le,
        fun e => congrArg Nat.succ (same (e.imp (mul_left_cancel₀ bp.ne') (mul_left_cancel₀ bp.ne')))⟩
    have far := lt_of_not_ge h
    have tp := bp.trans far
    by_cases near : ‖t-c‖ < a
    · simp only [curveOpen,insideRoots,Multiset.filter_cons,if_pos near,if_neg h,zero_add,
        Multiset.singleton_add,Multiset.card_cons,max_eq_left near.le,max_eq_right far.le,pow_succ' p
          (Multiset.filter (fun x => ‖x-c‖ < a) s).card,
        show ∀ x y : ℝ, a*x*(p*y) = b*(x*y) by intros; rw [←rel]; ring]
      have strict := (mul_lt_mul_of_pos_right far (mul_pos (nz s) (pow_pos pp _))).trans_le
        (mul_le_mul_of_nonneg_left low tp.le)
      rw [mul_assoc a]
      have other := (mul_le_mul_of_nonneg_left up tp.le).trans_lt
        (mul_lt_mul_of_pos_right near (mul_pos (nz s) (pow_pos pp _)))
      exact ⟨strict.le,other.le,fun e => (other.ne (e.resolve_left strict.ne)).elim⟩
    · simp only [curveOpen,insideRoots,Multiset.filter_cons,if_neg near,if_neg h,zero_add,
        max_eq_right (le_of_not_gt near),max_eq_right far.le,mul_assoc ‖t-c‖]
      exact ⟨mul_le_mul_of_nonneg_left low tp.le,mul_le_mul_of_nonneg_left up tp.le,
        fun e => same (e.imp (mul_left_cancel₀ tp.ne') (mul_left_cancel₀ tp.ne'))⟩

theorem DiskModel.enlarged (M : DiskModel P c l) (N : DiskModel P c r)
    (pu : IsPrimitiveRoot u 7) (rn : r ≠ 0) (rel : ‖r‖*‖u-1‖ = ‖l‖) :
    ‖N.coeff‖*‖u-1‖^(curveOpen P.roots c ‖r‖).card ≤ ‖M.coeff‖ ∧
    ‖M.coeff‖ ≤ ‖N.coeff‖*‖u-1‖^(insideRoots P.roots c ‖l‖).card ∧
    (‖N.coeff‖*‖u-1‖^(curveOpen P.roots c ‖r‖).card = ‖M.coeff‖ ∨
      ‖M.coeff‖ = ‖N.coeff‖*‖u-1‖^(insideRoots P.roots c ‖l‖).card →
      (curveOpen P.roots c ‖r‖).card = (insideRoots P.roots c ‖l‖).card) := by
  obtain ⟨lo,hi,eq⟩ := higher_mass_interval c P.roots (norm_pos_iff.mpr rn) (curve_pi_pos pu)
    rel (curve_pi_small pu)
  have ne : ‖P.leadingCoeff‖ ≠ 0 := by
    intro z
    have h := norm_ne_zero_iff.mpr M.nonzero
    rw [M.norm,z,zero_mul] at h
    contradiction
  rw [M.norm,N.norm,mul_assoc,mul_assoc _ (curveMass ..)]
  exact ⟨mul_le_mul_of_nonneg_left lo (norm_nonneg _),mul_le_mul_of_nonneg_left hi
    (norm_nonneg _),fun e => eq (e.imp (mul_left_cancel₀ ne) (mul_left_cancel₀ ne))⟩

end
end A066023.Parametric
