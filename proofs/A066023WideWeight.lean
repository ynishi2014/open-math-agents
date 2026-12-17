import A066023WideOrigin

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u c l : L} {P : ℚ[X]}

theorem wide_fixed_coeff (P : ℚ[X]) (σ : L ≃ₐ[ℚ] L) (fixed : σ c = c) (i : ℕ) :
    σ ((curveScale (P.map (algebraMap ℚ L)-1) c 1).coeff i) =
      (curveScale (P.map (algebraMap ℚ L)-1) c 1).coeff i := by
  let f := σ.toRingEquiv.toRingHom
  have eq : f.comp (algebraMap ℚ L) = algebraMap ℚ L := RingHom.ext (fun q => σ.commutes q)
  have sc : f c = c := fixed
  change f _ = _
  rw [←coeff_map,curveScale,map_comp,Polynomial.map_sub,Polynomial.map_map,eq,Polynomial.map_one,
    Polynomial.map_add,Polynomial.map_C,sc,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,map_one]

theorem wide_weight (pu : IsPrimitiveRoot u 7) (cm : c ∈ ℚ⟮u⟯) (lm : l ∈ ℚ⟮u⟯)
    (ln : l ≠ 0) {n : ℤ} (nl : ‖l‖ = ‖u-1‖^n)
    (s : Fin 6) (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(s.val+1)) (iso : ∀ t, ‖σ t‖ = ‖t‖)
    (fixed : σ c = c) (i : ℕ) (t : ℤ)
    (size : ‖(curveScale (P.map (algebraMap ℚ L)-1) c l).coeff i‖ = ‖u-1‖^t) :
    (diskIndex s ^ n)^i = diskIndex s ^ t := by
  let a := (curveScale (P.map (algebraMap ℚ L)-1) c 1).coeff i
  have _ := ln
  have rot := curve_rotate_order pu (curve_scale_mem P cm lm i) t size s σ su iso
  have src := (curve_rotate_order pu lm n nl s σ su iso).pow i
  apply src.unique
  rw [wide_scale_coeff] at rot size
  have na : a ≠ 0 := by
    intro z
    change ‖a*l^i‖ = _ at size
    rw [z,zero_mul,norm_zero] at size
    exact (zpow_pos (curve_pi_pos pu) t).ne size
  rw [map_mul,wide_fixed_coeff P σ fixed,map_pow,mul_div_mul_left _ _ na,←div_pow] at rot
  exact rot

variable (M : DiskModel (P.map (algebraMap ℚ L)-1) c l)

theorem wide_weight_first (pu : IsPrimitiveRoot u 7) (cm : c ∈ ℚ⟮u⟯) (lm : l ∈ ℚ⟮u⟯)
    (ln : l ≠ 0) {n : ℤ} (nl : ‖l‖ = ‖u-1‖^n)
    (s : Fin 6) (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(s.val+1)) (iso : ∀ t, ‖σ t‖ = ‖t‖)
    (fixed : σ c = c) (e : M.coeff = u-1) (i : ℕ)
    (nz : (M.poly.map curveRed).coeff i ≠ 0) :
    (diskIndex s ^ n)^i = diskIndex s := by
  rw [coeff_map] at nz
  have eq : ‖curveIn (M.poly.coeff i)‖ = 1 :=
    le_antisymm (curveIn_bound _) (le_of_not_gt (fun ht => nz ((curveRed_zero _).mpr ht)))
  have wt := wide_weight (P := P) pu cm lm ln nl s σ su iso fixed i 1
  rw [M.scaled,coeff_C_mul,coeff_map,norm_mul,eq,mul_one,e,zpow_one,zpow_one] at wt
  exact wt rfl

theorem wide_residue_first (pu : IsPrimitiveRoot u 7) (cm : c ∈ ℚ⟮u⟯) (lm : l ∈ ℚ⟮u⟯)
    (e : M.coeff = u-1) (i : ℕ) :
    ((M.poly.map curveRed).coeff i)^7 = (M.poly.map curveRed).coeff i := by
  have mem := curve_scale_mem P cm lm i
  rw [M.scaled,coeff_C_mul,coeff_map,e] at mem
  have ne := sub_ne_zero.mpr (pu.ne_one (by decide))
  have m := div_mem mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _))
  rw [mul_div_cancel_left₀ _ ne] at m
  obtain ⟨a,_,ha⟩ := curve_field_frobenius pu m
  rw [coeff_map,ha,curve_frobenius_nat]


end
end A066023.Parametric
