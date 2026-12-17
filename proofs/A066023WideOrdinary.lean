import A066023WideExpansion
import A066023WideContract

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}
variable (E : WideExpansion D i l)

theorem WideExpansion.red :
    E.P.map curveRed = C (curveRed E.a) * X^7 := by
  rw [E.eq,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_mul,Polynomial.map_C,curveUniform_red,C_0,zero_mul,add_zero]

theorem WideExpansion.red_degree : (E.P.map curveRed).natDegree = 7 := by
  rw [E.red,natDegree_C_mul E.unit,natDegree_X_pow]

theorem WideExpansion.eval (y : L) :
    aeval (D.c i+l*y) g-1 = (u-1)*(E.P.map curveIn).eval y := by
  have e := congrArg (Polynomial.eval y) E.link
  simpa only [curveScale,eval_comp,eval_add,eval_C,eval_mul,eval_X,WideData.basePoly,
    eval_sub,eval_map_algebraMap,eval_one] using e

theorem WideExpansion.nonzero : E.P.map curveIn ≠ 0 := by
  intro e
  have pz : E.P = 0 := Polynomial.map_injective curveIn curveIn_inj (by rw [e,Polynomial.map_zero])
  have d := E.red_degree
  rw [pz,Polynomial.map_zero,natDegree_zero] at d
  contradiction

theorem WideExpansion.six_near (ln : l ≠ 0) (full : D.group ‖l‖ i = Finset.univ) :
    6 ≤ (insideRoots (E.P.map curveIn).roots 0 ‖u-1‖).card := by
  let t (j : Fin 6) := (D.c j-D.c i)/l
  have inv (j) : D.c i+l*t j = D.c j := by
    unfold t; rw [mul_div_cancel₀ _ ln,add_sub_cancel]
  have inj : Function.Injective t := by
    intro j k eq; apply D.inj; rw [←inv j,←inv k,eq]
  have root (j) : (E.P.map curveIn).eval (t j) = 0 := by
    have e := E.eval (t j)
    rw [inv,(D.center j).1,sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr (D.pu.ne_one (by decide)))
  have dv : ∏ j, (X-C (t j)) ∣ E.P.map curveIn :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
      (fun j => dvd_iff_isRoot.mpr (root j))
  have le : Finset.univ.val.map t ≤ (E.P.map curveIn).roots := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots E.nonzero _).mp
    rw [Multiset.map_map]; exact dv
  have all : insideRoots (Finset.univ.val.map t) 0 ‖u-1‖ = Finset.univ.val.map t := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hx
    rw [sub_zero]
    apply curve_field_gap D.pu (div_mem
      (sub_mem (curve_centers_mem D.A j u) (curve_centers_mem D.A i u)) E.field)
    have le' := (Finset.mem_filter.mp (show j ∈ D.group ‖l‖ i by rw [full]; simp)).2
    let a := curveInt (t j) (by
      unfold t; rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr ln),one_mul]; exact le')
    have z : (E.P.map curveRed).eval (curveRed a) = 0 := by
      rw [eval_map,eval₂_at_apply]
      have h : E.P.eval a = 0 := by
        apply curveIn_inj; rw [map_zero,←eval₂_at_apply,←eval_map]; exact root j
      rw [h,map_zero]
    rw [E.red,eval_mul,eval_C,eval_pow,eval_X,mul_eq_zero] at z
    exact (curveRed_zero a).mp (eq_zero_of_pow_eq_zero (z.resolve_left E.unit))
  have cmp := Multiset.card_le_card (Multiset.filter_le_filter (fun x => ‖x-(0:L)‖ ≤ ‖u-1‖) le)
  change (insideRoots _ _ _).card ≤ (insideRoots _ _ _).card at cmp
  simpa only [all,Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin] using cmp

/-- Six centers in the closed smaller disk and seven roots in the open
larger one force a strict estimate on all coefficients below degree six. -/
theorem WideExpansion.ordinary (ln : l ≠ 0) (full : D.group ‖l‖ i = Finset.univ) :
    X^6 ∣ E.Q.map curveRed := by
  obtain ⟨M⟩ := disk_models E.nonzero 0 (u-1)
    (sub_ne_zero.mpr (D.pu.ne_one (by decide)))
  obtain ⟨N⟩ := disk_models E.nonzero 0 1 one_ne_zero
  have nz : E.P.map curveRed ≠ 0 := by
    rw [E.red]; exact mul_ne_zero (C_ne_zero.mpr E.unit) (pow_ne_zero 7 X_ne_zero)
  obtain ⟨one,_,op⟩ := wide_disk_one E.P nz N
  have seven : 7 ≤ rootMultiplicity 0 (E.P.map curveRed) := by
    rw [le_rootMultiplicity_iff nz,map_zero,sub_zero,E.red]
    exact dvd_mul_left _ _
  obtain ⟨_,ub,eq⟩ := M.enlarged N D.pu one_ne_zero (by simp)
  rw [norm_one,one,one_mul,one_mul,op] at eq
  rw [one,one_mul] at ub
  have low := E.six_near ln full
  have small : ‖M.coeff‖ < ‖u-1‖^6 := by
    apply lt_of_le_of_ne (ub.trans (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le low))
    intro e
    have same := le_antisymm (e.ge.trans ub)
      (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le low)
    have n := (pow_right_strictAnti₀ (curve_pi_pos D.pu) (curve_pi_small D.pu)).injective same
    have := eq (.inr (e.trans same))
    omega
  apply X_pow_dvd_iff.mpr
  intro j hj
  have le := (wide_coeff_on_disk M j).trans_lt small
  rw [taylor_zero,coeff_map,E.eq,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),
    mul_zero,zero_add,coeff_C_mul,map_mul,curveUniform_val,norm_mul] at le
  rw [coeff_map,curveRed_zero]
  by_contra! big
  apply le.not_ge
  calc
    _ ≤ ‖u-1‖^(j+1) := pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le hj
    _ = ‖u-1‖*‖u-1‖^j := pow_succ' _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) big)
      (pow_nonneg (norm_nonneg _) _)

end
end A066023.Parametric
