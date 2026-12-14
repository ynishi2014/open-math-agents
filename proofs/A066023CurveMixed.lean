import A066023CurveDiskMass

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

theorem curve_pure_of_derivative {P : CurveResidue[X]} (small : P.natDegree ≤ 9)
    (der : derivative P = 0) (at0 : P.eval 0 = 0) :
    P = C (P.coeff 7)*X^7 := by
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  split
  · rename_i e; subst i; simp
  · rename_i e
    rw [mul_zero]
    by_cases big : 9 < i
    · exact coeff_eq_zero_of_natDegree_lt (small.trans_lt big)
    cases i with
    | zero => simpa [← coeff_zero_eq_eval_zero] using at0
    | succ i =>
      have hz := congrArg (fun Q : CurveResidue[X] => Q.coeff i) der
      simp only [coeff_derivative,coeff_zero,←Nat.cast_succ] at hz
      exact (mul_eq_zero.mp hz).resolve_right
        (by intro t; rw [CharP.cast_eq_zero_iff CurveResidue 7] at t; omega)

variable {g h : ℚ[X]} {u : L} (D : HigherData g h u)

theorem HigherData.group_count {l : L} {i : Fin 6} (M : DiskModel D.basePoly (D.c i) l) :
    (M.poly.map curveRed).natDegree = (D.group ‖l‖ i).card +
      (insideRoots D.extra (D.c i) ‖l‖).card := by
  rw [M.closed,D.roots]
  unfold insideRoots
  rw [Multiset.filter_add,Multiset.card_add,Multiset.filter_map,Multiset.card_map]
  rfl

theorem HigherData.group_pos (r : ℝ) (pos : 0 ≤ r) (i : Fin 6) :
    0 < (D.group r i).card := Finset.card_pos.mpr ⟨i,by simp [HigherData.group,pos]⟩

theorem HigherData.group_full (r : ℝ) (i : Fin 6) (size : 3 < (D.group r i).card) :
    D.group r i = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro k
  by_contra hk
  have sep : Disjoint (D.group r i) (D.group r k) := by
    apply Finset.disjoint_left.mpr
    intro j hi hj
    have b := (Finset.mem_filter.mp hj).2
    rw [norm_sub_rev] at b
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (curve_ultra _ (D.c j) _).trans (max_le b (Finset.mem_filter.mp hi).2)⟩)
  have le := Finset.card_le_univ (D.group r i ∪ D.group r k)
  rw [Finset.card_union_of_disjoint sep,Fintype.card_fin] at le
  have := D.group_le r i k
  omega

theorem HigherData.mixed {l : L} {i : Fin 6} (M : DiskModel D.basePoly (D.c i) l)
    (size : ‖M.coeff‖ = ‖u-1‖) (lm : l ∈ ℚ⟮u⟯) (ln : l ≠ 0)
    (extra : 0 < (insideRoots D.extra (D.c i) ‖l‖).card) :
    D.group ‖l‖ i = Finset.univ ∧ (insideRoots D.extra (D.c i) ‖l‖).card = 1 ∧
      (M.poly.map curveRed).natDegree = 7 ∧
      M.poly.map curveRed = C ((M.poly.map curveRed).coeff 7)*X^7 := by
  have gp := D.group_pos ‖l‖ (norm_nonneg _) i
  have count := D.group_count M
  have pos : 0 < (M.poly.map curveRed).natDegree := by omega
  have der : derivative (M.poly.map curveRed) = 0 := by
    by_contra nz
    have bound := D.disk_foreign M size lm ln pos nz
    have all := (D.mass_bound ‖l‖ i D.other D.other_map).trans
      (Nat.mul_le_mul_right _ D.other_bound)
    omega
  have ub : (M.poly.map curveRed).natDegree ≤ 9 := by
    have le := Multiset.card_le_card
      (Multiset.filter_le (fun x => ‖x-D.c i‖ ≤ ‖l‖) D.basePoly.roots)
    rw [M.closed]
    apply le.trans
    apply (card_roots' _).trans
    unfold HigherData.basePoly
    rw [←C_1,natDegree_sub_C,natDegree_map]; exact D.hi
  have zero : (M.poly.map curveRed).eval 0 = 0 := by
    have e := M.eval 0
    rw [map_zero,mul_zero,add_zero,show D.basePoly.eval (D.c i) = 0 by
      unfold HigherData.basePoly; rw [eval_sub,eval_map_algebraMap,(D.center i).1,eval_one,
        sub_self]] at e
    have x := (mul_eq_zero.mp e.symm).resolve_left M.nonzero
    have y : M.poly.eval 0 = 0 := curveIn_inj (by rw [x,map_zero])
    rw [←map_zero curveRed,eval_map,eval₂_at_apply,y,map_zero]
  have eq := curve_pure_of_derivative ub der zero
  have d : (M.poly.map curveRed).natDegree = 7 := by
    have ne := M.nz
    rw [eq] at ne
    rw [eq,natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
      natDegree_C,natDegree_X_pow,zero_add]
  have ex := D.mass_bound ‖l‖ i D.extra (curve_rational_roots_map D.J)
  have ex' := ex.trans (Nat.mul_le_mul_right _ (show D.extra.card ≤ 3 by
    rw [D.extra_card]; have := D.hi; omega))
  have full := D.group_full ‖l‖ i (by omega)
  rw [full,Finset.card_univ,Fintype.card_fin] at count
  exact ⟨full,by omega,d,eq⟩

end
end A066023.Parametric
