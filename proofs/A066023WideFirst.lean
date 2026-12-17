import A066023WideSeventh

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

theorem wide_pure_of_derivative {P : CurveResidue[X]} (small : P.natDegree ≤ 11)
    (der : derivative P = 0) (at0 : P.eval 0 = 0) :
    P = C (P.coeff 7)*X^7 := by
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  split
  · rename_i e; subst i; simp
  · rename_i e
    rw [mul_zero]
    by_cases big : 11 < i
    · exact coeff_eq_zero_of_natDegree_lt (small.trans_lt big)
    cases i with
    | zero => simpa [← coeff_zero_eq_eval_zero] using at0
    | succ i =>
      have hz := congrArg (fun Q : CurveResidue[X] => Q.coeff i) der
      simp only [coeff_derivative,coeff_zero,←Nat.cast_succ] at hz
      exact (mul_eq_zero.mp hz).resolve_right
        (by intro t; rw [CharP.cast_eq_zero_iff CurveResidue 7] at t; omega)

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}

theorem WideData.pure_disk (M : DiskModel D.basePoly (D.c i) l)
    (der : derivative (M.poly.map curveRed) = 0) :
    D.group ‖l‖ i = Finset.univ ∧ (insideRoots D.extra (D.c i) ‖l‖).card = 1 ∧
      (M.poly.map curveRed).natDegree = 7 ∧
      M.poly.map curveRed = C ((M.poly.map curveRed).coeff 7)*X^7 := by
  have count := D.group_count M
  have ub : (M.poly.map curveRed).natDegree ≤ 11 := by
    have le := Multiset.card_le_card
      (Multiset.filter_le (fun x => ‖x-D.c i‖ ≤ ‖l‖) D.basePoly.roots)
    rw [M.closed]
    apply le.trans
    apply (card_roots' _).trans
    unfold WideData.basePoly
    rw [←C_1,natDegree_sub_C,natDegree_map]; exact D.hi
  have zero : (M.poly.map curveRed).eval 0 = 0 := by
    have e := M.eval 0
    rw [map_zero,mul_zero,add_zero,show D.basePoly.eval (D.c i) = 0 by
      unfold WideData.basePoly; rw [eval_sub,eval_map_algebraMap,(D.center i).1,eval_one,
        sub_self]] at e
    have x := (mul_eq_zero.mp e.symm).resolve_left M.nonzero
    have y : M.poly.eval 0 = 0 := curveIn_inj (by rw [x,map_zero])
    rw [←map_zero curveRed,eval_map,eval₂_at_apply,y,map_zero]
  have eq := wide_pure_of_derivative ub der zero
  have d : (M.poly.map curveRed).natDegree = 7 := by
    have ne := M.nz
    rw [eq] at ne
    rw [eq,natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
      natDegree_C,natDegree_X_pow,zero_add]
  have ex := D.mass_bound ‖l‖ i D.extra (curve_rational_roots_map D.J)
  have ex' := ex.trans (Nat.mul_le_mul_right _ (show D.extra.card ≤ 5 by
    rw [D.extra_card]; have := D.hi; omega))
  have full := D.group_full ‖l‖ i (by omega)
  rw [full,Finset.card_univ,Fintype.card_fin] at count
  exact ⟨full,by omega,d,eq⟩

include D in
theorem WideData.output_ne : h.map (algebraMap ℚ L) - 1 ≠ 0 := by
  intro he
  have e := congrArg (Polynomial.eval (D.c 0)) he
  rw [eval_sub,eval_map_algebraMap,(D.center _).2,eval_one,eval_zero] at e
  exact (curve_primitive_pow D.pu 0).ne_one (by decide) (sub_eq_zero.mp e)

include D in
theorem WideData.output_pow_ne : (h.map (algebraMap ℚ L))^7 - 1 ≠ 0 := by
  intro eq
  have d := congrArg natDegree eq
  rw [←C_1,natDegree_sub_C,natDegree_pow,natDegree_map,natDegree_zero] at d
  have constant (x y : L) : aeval x h = aeval y h := by
    rw [eq_C_of_natDegree_eq_zero (show h.natDegree = 0 by omega),aeval_C,aeval_C]
  have e' := (D.center 0).2.symm.trans ((constant _ _).trans (D.center 1).2)
  exact (by decide : ¬ ((0:Fin 6).val+1 = (1:Fin 6).val+1))
    (D.pu.pow_inj (by decide) (by decide) e')


/-- The two normalizations have exactly the same norm on a separable disk. -/
theorem WideData.separable_size (M : DiskModel D.basePoly (D.c i) l)
    (N : DiskModel (h.map (algebraMap ℚ L)-1) (D.c i) l)
    (ln : l ≠ 0) (size : ‖M.coeff‖ = ‖u-1‖)
    (der : derivative (M.poly.map curveRed) ≠ 0) :
    ‖N.coeff‖ = ‖u-1‖ := by
  have low := N.bound 0
  rw [map_zero,mul_zero,add_zero,eval_sub,eval_map_algebraMap,(D.center i).2,eval_one,
    ←curve_pi_eq D.pu (curve_primitive_pow D.pu i)] at low
  refine le_antisymm (le_of_not_gt fun big => ?_) low
  obtain ⟨A,w,sa,ra,we⟩ := wide_seventh D.pu M size.ge
  obtain ⟨B,v,sb,rb,ve⟩ := wide_seventh D.pu N low
  have nw : w ≠ 0 := mt we.mp size.le.not_gt
  rw [ve.mpr big,map_zero,zero_mul,add_zero] at rb
  have pos : 0 < (M.poly.map curveRed).natDegree := by
    rw [D.group_count M]
    have := D.group_pos ‖l‖ (norm_nonneg _) i
    omega
  have na : A.map curveRed ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [ra,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
    · omega
    · exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_pow]; omega)
  have nb : B.map curveRed ≠ 0 := by rw [rb]; exact pow_ne_zero _ N.nz
  have dv := Polynomial.map_dvd (algebraMap ℚ L) D.dv
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one] at dv
  have red := wide_red_divides ln dv (WideData.output_pow_ne (D := D)) (pow_ne_zero 7 M.nonzero)
    (pow_ne_zero 7 N.nonzero) na nb sa sb
  rw [ra,rb] at red
  have gap := wide_separable_lower der nw N.nz red
  rw [N.closed,D.group_count M] at gap
  have ub := D.output_bound i ‖l‖
  rw [Polynomial.map_sub,Polynomial.map_one] at ub
  omega

end
end A066023.Parametric
