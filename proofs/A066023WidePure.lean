import A066023WideVanish

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}
variable (E : WideExpansion D i l)

theorem WideExpansion.approx (ln : l ≠ 0) (full : D.group ‖l‖ i = Finset.univ)
    {s : CurveO} (m : curveIn s ∈ ℚ⟮u⟯) (e : curveRed E.a * curveRed s ^ 7 = 1) (j : Fin 6) :
    ‖curveIn E.a*((j.succ.val:L)*curveIn s)^7-(u^j.succ.val-1)/(u-1)‖ < ‖u-1‖ := by
  let z : CurveO := j.succ.val*s
  have b : ‖curveIn (curveUniform D.pu*E.Q.eval z)‖ < ‖u-1‖ := by
    have sm : ‖curveIn (E.Q.eval z)‖ < 1 := by
      rw [←curveRed_zero,←eval₂_at_apply,←eval_map,E.vanish ln full,eval_zero]
    rw [map_mul,curveUniform_val,norm_mul]
    exact mul_lt_of_lt_one_right (curve_pi_pos D.pu) sm
  have t := wide_sub_small (E.multiple ln m e j).1 b
  change ‖curveIn (E.P.eval z-wideTarget D.pu j.succ.val)-_‖ < _ at t
  rw [E.eq,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_C,map_sub,map_add,
    sub_right_comm,add_sub_cancel_right,map_mul,map_pow,wideTarget,curveInt_val] at t
  unfold z at t
  rwa [map_mul curveIn (j.succ.val:CurveO),map_natCast] at t

include E in
theorem WideExpansion.impossible (ln : l ≠ 0) (full : D.group ‖l‖ i = Finset.univ) : False := by
  obtain ⟨s,m,e⟩ := E.inverse
  have h1 := E.approx ln full m e 0
  have h2 := E.approx ln full m e 1
  have nu := sub_ne_zero.mpr (D.pu.ne_one (by decide))
  rw [show (0:Fin 6).succ.val = 1 from rfl,Nat.cast_one,one_mul,pow_one,div_self nu] at h1
  rw [show (1:Fin 6).succ.val = 2 from rfl,Nat.cast_ofNat,
    show (u^2-1)/(u-1) = u+1 by apply (div_eq_iff nu).mpr; ring] at h2
  have sm : ‖(2:L)‖ ≤ 1 := by simpa using norm_natCast_le_one L 2
  have a : ‖(2:L)^7*(curveIn E.a*curveIn s^7-1)‖ < ‖u-1‖ := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) sm)).trans_lt h1
  have b := wide_sub_small h2 a
  have d : ‖(18:L)*7‖ < ‖u-1‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using norm_natCast_le_one L 18)).trans_lt
      (wide_small_seven D.pu)
  have t := wide_sub_small d b
  rw [show (18:L)*7-(curveIn E.a*(2*curveIn s)^7-(u+1)-2^7*(curveIn E.a*curveIn s^7-1)) = u-1 by ring] at t
  exact lt_irrefl _ t

theorem WideData.separable (M : DiskModel D.basePoly (D.c i) l)
    (ln : l ≠ 0) (size : ‖M.coeff‖ = ‖u-1‖)
    (ev : aeval (D.c i+l) g = u) :
    derivative (M.poly.map curveRed) ≠ 0 := by
  intro der
  obtain ⟨r,rn,eq,⟨E⟩⟩ := D.pure_expansion M ln size ev der
  exact E.impossible rn (by rw [eq]; exact (D.pure_disk M der).1)


end
end A066023.Parametric
