import A066023CurveMultiplicity

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u l : L} {D : HigherData g h u} {i : Fin 6}

theorem HigherData.no_mixed (M : DiskModel D.basePoly (D.c i) l)
    (size : ‖M.coeff‖ = ‖u-1‖) (ln : l ≠ 0) (lm : l ∈ ℚ⟮u⟯)
    (ev : aeval (D.c i+l) g = u) :
    (insideRoots D.extra (D.c i) ‖l‖).card = 0 := by
  by_contra! non
  obtain ⟨full,_,deg,pure⟩ := D.mixed M size lm ln (by omega)
  obtain ⟨E⟩ := D.expansion M size lm pure
  have zero := D.mixed_zero M size ln lm deg ev full E
  obtain ⟨x,_,_,mx,_,hx,_⟩ := D.two_points M size ln lm deg 1
  change aeval (D.c i+l*curveIn x) g = u^2 at hx
  have unit : ‖curveIn x‖ = 1 := by
    refine le_antisymm (curveIn_bound _) (le_of_not_gt fun lt => ?_)
    have nz : ((2:ℕ):CurveResidue) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff CurveResidue 7]; decide
    exact nz ((E.residue ev hx).symm.trans ((curveRed_zero _).mpr lt))
  apply curve_no_double_frobenius D.pu mx unit
  have pn := sub_ne_zero.mpr (D.pu.ne_one (by decide))
  have one := E.fiber (m := 1) (z := 1) (by rw [map_one,mul_one,ev,pow_one])
  rw [pow_one,div_self pn,one_pow,mul_one,map_add,map_mul,curveUniform_val] at one
  have two := E.fiber hx
  rw [show (u^2-1)/(u-1) = u+1 from (div_eq_iff pn).mpr (by ring),
    map_add,map_mul,map_pow,map_mul,curveUniform_val] at two
  have small (z) : ‖curveIn (E.Q.eval z)‖ < 1 := by
    rw [←curveRed_zero,←eval₂_at_apply,←eval_map,zero,eval_zero]
  rw [show u+1-curveIn x^7 = (u-1)*(curveIn (E.Q.eval x)-curveIn (E.Q.eval 1)*curveIn x^7)
    by linear_combination -two+curveIn x^7*one,norm_mul]
  apply mul_lt_of_lt_one_right (curve_pi_pos D.pu)
  rw [sub_eq_add_neg]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_neg,norm_mul,norm_pow,unit,one_pow,mul_one]
  exact max_lt (small _) (small _)

variable (D : HigherData g h u)

theorem HigherData.simple :
    ∃ (i : Fin 6) (l : L) (_ : l ∈ ℚ⟮u⟯) (_ : l ≠ 0)
      (M : DiskModel D.basePoly (D.c i) l),
      ‖M.coeff‖ = ‖u-1‖ ∧ aeval (D.c i+l) g = u ∧
      (M.poly.map curveRed).natDegree = 1 ∧
      (∀ j, j ≠ i → ‖l‖ < ‖D.c j-D.c i‖) ∧
      ∀ t ∈ D.extra, ‖l‖ < ‖t-D.c i‖ := by
  obtain ⟨i,l,lm,ln,M,size,ev,least⟩ := D.anchor
  have empty := D.no_mixed M size ln lm ev
  have far (t) (ht : t ∈ D.extra) : ‖l‖ < ‖t-D.c i‖ := by
    by_contra! le
    have mem : t ∈ insideRoots D.extra (D.c i) ‖l‖ := Multiset.mem_filter.mpr ⟨ht,le⟩
    rw [Multiset.card_eq_zero.mp empty] at mem
    exact Multiset.notMem_zero _ mem
  have sep (j) (ne : j ≠ i) : ‖l‖ < ‖D.c j-D.c i‖ := by
    have s := D.separate (add_mem (curve_centers_mem D.A i u) lm) ev i
      (by rw [add_sub_cancel_left]; exact least) (by
        intro t ht
        rw [add_sub_cancel_left,norm_sub_rev]
        by_contra! le
        exact (far t ht).not_ge ((curve_ultra _ (D.c i+l) _).trans
          (max_le le (by rw [add_sub_cancel_left])))) j ne
    rwa [add_sub_cancel_left] at s
  refine ⟨i,l,lm,ln,M,size,ev,?_,sep,far⟩
  have gr : D.group ‖l‖ i = {i} := by
    ext j
    by_cases e : j = i
    · subst j; simp [HigherData.group]
    · simp [HigherData.group,e,(sep j e).not_ge]
  rw [D.group_count M,gr,Finset.card_singleton,empty,add_zero]

end
end A066023.Parametric
