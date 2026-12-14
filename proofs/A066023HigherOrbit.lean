import A066023HigherTriple

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven
theorem HigherCluster.orbit (pu : IsPrimitiveRoot u 7)
    (full : ∀ i, i ∈ B.group) (z : Fin 6 → F) (inj : Set.InjOn z B.group)
    (ev : ∀ i (hi : i ∈ B.group), curveRed (B.point hi 0) = algebraMap F CurveResidue (z i)) :
    curveOrbit z := by
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu 2)
  obtain ⟨k,hk⟩ := curve_field_order pu B.field B.scale_ne
  let a := diskIndex 2 ^ k
  let c (i : Fin 6) := D.t 0 i
  let p (i : Fin 6) := B.point (full i) 0
  let r := exponentMul 2
  have move (i) : σ (c i) = c (r i) := by
    unfold c r; rw [D.at_zero,D.at_zero,HigherData.c,curve_centers_rotate pu D.A 2 σ su]
  have sub (i j) : curveIn (p i-p j) = (c i-c j)/B.scale := by
    rw [map_sub]; exact B.coord_sub _ _ _ _
  have diff (i j) : z (r i) - z (r j) = a*(z i-z j) := by
    by_cases h : i = j
    · simp [h]
    have d := B.point_sep (full i) (full j) (by simpa using h) 0
    change ‖curveIn (p i)-curveIn (p j)‖ = 1 at d
    rw [←map_sub,sub,norm_div,div_eq_iff B.scale_pos.ne',one_mul] at d
    have mem : c i-c j ∈ ℚ⟮u⟯ := sub_mem (D.center_mem _) (D.center_mem _)
    have rot := curve_rotate_order pu mem k (d.trans hk) 2 σ su iso
    let w := curveInt _ rot.le
    have eq : p (r i)-p (r j) = w * (p i-p j) := by
      apply curveIn_inj
      have ne : c i-c j ≠ 0 := norm_pos_iff.mp (d.symm ▸ B.scale_pos)
      rw [map_mul,sub,sub,←move,←move,←map_sub]
      unfold w
      rw [curveInt_val,←mul_div_assoc,div_mul_cancel₀ _ ne]
    have h := congrArg curveRed eq
    apply (algebraMap F CurveResidue).injective
    rw [map_sub,map_mul,show curveRed w = algebraMap F CurveResidue a from rot.red] at h
    simp only [map_sub,p,ev] at h
    simpa only [map_sub,map_mul,a] using h
  apply seven_orbit_of_generator _ (fun i j e => inj (full i) (full j) e)
    a (z (r 0)-a*z 0)
  intro i
  exact show z (r i) = a*z i+(z (r 0)-a*z 0) by
    linear_combination diff i 0

end
end A066023.Parametric
