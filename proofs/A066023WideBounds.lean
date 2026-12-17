import A066023WidePrimitive

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}
variable (E : WideExpansion D i l)

theorem wide_sub_small {x y : L} {a : ℝ} (sx : ‖x‖ < a) (sy : ‖y‖ < a) :
    ‖x-y‖ < a := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max ..).trans_lt (max_lt sx (by rw [norm_neg]; exact sy))

theorem wide_small_seven (pu : IsPrimitiveRoot u 7) : ‖(7:L)‖ < ‖u-1‖ := by
  rw [curve_norm_seven,←curve_pi_norm pu]
  simpa using pow_right_strictAnti₀ (curve_pi_pos pu) (curve_pi_small pu) (by decide : 1 < 6)

theorem WideExpansion.bounds (ln : l ≠ 0) (j : Fin 6)
    {z : CurveO} (zm : curveIn z ∈ ℚ⟮u⟯)
    (zr : curveRed E.a * curveRed z ^ 7 = ((j.val+1 : ℕ):CurveResidue)) :
    ‖curveIn (E.P.eval z-wideTarget D.pu (j.val+1))‖ < ‖u-1‖ ∧
      (derivative (E.Q.map curveRed)).eval (curveRed z) = 0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (u-1) (by decide : 0 < 5)
  have nt : t ≠ 0 := by intro e; rw [e,zero_pow (by decide)] at ht; exact D.pu.ne_one (by decide) (sub_eq_zero.mp ht.symm)
  have nt5 : ‖t‖^5 = ‖u-1‖ := by rw [←norm_pow,ht]
  have st : ‖t‖ < 1 := by
    by_contra! h
    exact (curve_pi_small D.pu).not_ge (nt5 ▸ one_le_pow₀ h (n := 5))
  have anti := pow_right_strictAnti₀ (norm_pos_iff.mpr nt) st
  have deg : ((E.P-C (wideTarget D.pu (j.val+1))).map curveRed).natDegree = 7 := by
    rw [Polynomial.map_sub,Polynomial.map_C,natDegree_sub_C,E.red_degree]
  obtain ⟨v,d⟩ := wide_disk_values (z := z) deg nt st.le (fun x hx le =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 5 ≠ 0)).mp
      ((E.near ln j zm zr x hx le).trans_eq nt5.symm))
  rw [eval_sub,eval_C] at v
  refine ⟨v.trans_lt ((anti (by decide : 5 < 7)).trans_eq nt5),?_⟩
  have dd := d.trans_lt ((anti (by decide : 5 < 6)).trans_eq nt5)
  rw [map_sub,derivative_C,sub_zero,E.eq,map_add,derivative_C_mul,derivative_X_pow,
    derivative_C_mul,eval_add,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X,
    eval_mul,eval_C,map_add] at dd
  have low : ‖curveIn (E.a*((7:CurveO)*z^(7-1)))‖ < ‖u-1‖ := by
    rw [map_mul,map_mul,map_pow,map_ofNat,norm_mul,norm_mul,norm_pow]
    exact lt_of_le_of_lt ((mul_le_of_le_one_left (by positivity) (curveIn_bound _)).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (curveIn_bound _)))) (wide_small_seven D.pu)
  norm_num only [Nat.cast_ofNat] at dd
  have b := wide_sub_small dd low
  rw [add_sub_cancel_left,map_mul,curveUniform_val,norm_mul] at b
  rw [derivative_map,eval_map,eval₂_at_apply,curveRed_zero]
  exact lt_of_mul_lt_mul_left (b.trans_eq (mul_one _).symm) (norm_nonneg _)


end
end A066023.Parametric
