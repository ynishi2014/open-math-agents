import A066023WideOrdinary

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}
variable (E : WideExpansion D i l)

theorem WideExpansion.inverse :
    ∃ s : CurveO, curveIn s ∈ ℚ⟮u⟯ ∧ curveRed E.a * curveRed s ^ 7 = 1 := by
  have n : ‖curveIn E.a‖ = 1 :=
    le_antisymm (curveIn_bound _) (le_of_not_gt (fun ht => E.unit ((curveRed_zero _).mpr ht)))
  let s := curveInt (curveIn E.a)⁻¹ (by rw [norm_inv,n,inv_one])
  have mem : curveIn s ∈ ℚ⟮u⟯ := inv_mem E.mem
  obtain ⟨k,_,hk⟩ := curve_field_frobenius D.pu mem
  have a : E.a*s = 1 := by
    apply curveIn_inj
    rw [map_mul,map_one,show curveIn s = _ from curveInt_val _ _,mul_inv_cancel₀]
    exact norm_ne_zero_iff.mp (by rw [n]; exact one_ne_zero)
  refine ⟨s,mem,?_⟩
  rw [hk,curve_frobenius_nat,←hk,←map_mul,a,map_one]

def wideTarget {u : L} (pu : IsPrimitiveRoot u 7) (m : ℕ) :=
  curveInt _ (curve_residue_power pu m).le

theorem WideExpansion.near (ln : l ≠ 0) (j : Fin 6)
    {z : CurveO} (zm : curveIn z ∈ ℚ⟮u⟯)
    (zr : curveRed E.a * curveRed z ^ 7 = ((j.val+1 : ℕ):CurveResidue))
    (x : L) (root : ((E.P-C (wideTarget D.pu (j.val+1))).map curveIn).eval x = 0)
    (le : ‖x‖ ≤ 1) : ‖x-curveIn z‖^5 ≤ ‖u-1‖ := by
  let v := u^(j.val+1)
  have pv : IsPrimitiveRoot v 7 := curve_primitive_pow D.pu j
  let y := D.c i+l*x
  rw [Polynomial.map_sub,Polynomial.map_C,eval_sub,eval_C,sub_eq_zero] at root
  have gy : aeval y g = v := by
    apply sub_left_inj (a := (1:L)) |>.mp
    unfold y
    rw [E.eval,root,wideTarget,curveInt_val,mul_div_cancel₀ _ (sub_ne_zero.mpr (D.pu.ne_one (by decide)))]
  rw [curve_pi_eq D.pu pv]
  apply D.relative_gap pv gy
  · obtain ⟨n,_,eq⟩ := pv.eq_pow_of_pow_eq_one D.pu.pow_eq_one
    have inc : ℚ⟮u⟯ ≤ ℚ⟮v⟯ := IntermediateField.adjoin_simple_le_iff.mpr
      (eq ▸ pow_mem (IntermediateField.mem_adjoin_simple_self ℚ v) n)
    have lift (b : L) (m : b ∈ ℚ⟮u⟯) : b ∈ (ℚ⟮v⟯)⟮y⟯ :=
      ((ℚ⟮v⟯)⟮y⟯).algebraMap_mem ⟨b,inc m⟩
    have hx : x = (y-D.c i)/l := by unfold y; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ ln]
    rw [hx]
    exact sub_mem (div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self _ y)
      (lift _ (curve_centers_mem _ _ _))) (lift _ E.field)) (lift _ zm)
  · let t := curveInt x le
    have hz : E.P.eval t = wideTarget D.pu (j.val+1) := by
      apply curveIn_inj; rw [←eval₂_at_apply,←eval_map]; exact root
    have r := (curve_residue_power D.pu (j.val+1)).red
    change curveRed (wideTarget D.pu (j.val+1)) = _ at r
    rw [←hz,←eval₂_at_apply,←eval_map,E.red,eval_mul,eval_C,eval_pow,eval_X,map_natCast,←zr] at r
    have eq : curveRed t = curveRed z := by
      apply sub_eq_zero.mp
      apply eq_zero_of_pow_eq_zero (n := 7)
      rw [sub_pow_char,mul_left_cancel₀ E.unit r,sub_self]
    have lt := (curveRed_zero (t-z)).mp (by rw [map_sub,eq,sub_self])
    rw [map_sub] at lt
    exact lt


end
end A066023.Parametric
