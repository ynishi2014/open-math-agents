import A066023DegreeSevenSlope

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "J" => Option (Fin 6)
variable {g h : ℚ[X]} {u : L}

structure SevenCluster (D : SevenGrid g h u) where
  origin : L
  origin_mem : origin ∈ ℚ⟮u⟯
  scale : L
  field : scale ∈ ℚ⟮u⟯
  large : D.R < ‖scale‖
  minimum : ∀ i j, i ≠ j → ‖scale‖ ≤ ‖D.t 0 i-D.t 0 j‖
  main : J
  has_main : ‖D.t 0 main-origin‖ ≤ ‖scale‖

variable {D : SevenGrid g h u} (B : SevenCluster D)

def SevenCluster.group := Finset.univ.filter (fun i => ‖D.t 0 i-B.origin‖ ≤ ‖B.scale‖)

theorem SevenCluster.mem {i} : i ∈ B.group ↔ ‖D.t 0 i-B.origin‖ ≤ ‖B.scale‖ := by
  simp [SevenCluster.group]

theorem SevenCluster.main_mem : B.main ∈ B.group := B.mem.mpr B.has_main

theorem SevenCluster.radius_le (pu : IsPrimitiveRoot u 7) :
    D.R / ‖B.scale‖ ≤ ‖u-1‖ := by
  obtain ⟨x,hx,r⟩ := D.radius
  have h := curve_field_gap pu (div_mem hx B.field) (by
    rw [norm_div,r,div_lt_iff₀ (D.pos.trans B.large),one_mul]
    exact B.large)
  rwa [norm_div,r] at h

theorem SevenCluster.scale_pos : 0 < ‖B.scale‖ := D.pos.trans B.large

theorem SevenCluster.scale_ne : B.scale ≠ 0 := norm_pos_iff.mp B.scale_pos

def SevenCluster.coord (a : Fin 7) (i : J) := (D.t a i - B.origin) / B.scale

theorem SevenCluster.coord_mem (i : J) :
    B.coord 0 i ∈ ℚ⟮u⟯ := div_mem (sub_mem (D.center_mem i) B.origin_mem) B.field

theorem SevenCluster.coord_sub (a b : Fin 7) (i j : J) :
    B.coord a i - B.coord b j = (D.t a i - D.t b j)/B.scale := by
  unfold SevenCluster.coord
  rw [←sub_div,sub_sub_sub_cancel_right]

theorem SevenCluster.coord_small (a : Fin 7) (i : J) :
    ‖B.coord a i - B.coord 0 i‖ < 1 := by
  rw [B.coord_sub,norm_div,div_lt_iff₀ B.scale_pos,one_mul]
  exact (D.near a i).trans_lt B.large

theorem SevenCluster.coord_bound {i : J} (hi : i ∈ B.group) (a : Fin 7) :
    ‖B.coord a i‖ ≤ 1 := by
  unfold SevenCluster.coord
  rw [norm_div,div_le_iff₀ B.scale_pos,one_mul]
  exact (curve_ultra _ (D.t 0 i) _).trans
    (max_le ((D.near a i).trans B.large.le) (B.mem.mp hi))

def SevenCluster.point {i : J} (hi : i ∈ B.group) (a : Fin 7) : CurveO :=
  curveInt _ (B.coord_bound hi a)

theorem SevenCluster.point_val {i : J} (hi : i ∈ B.group) (a : Fin 7) :
    curveIn (B.point hi a) = B.coord a i := rfl

theorem SevenCluster.point_eval {i : J} (hi : i ∈ B.group) (a : Fin 7) :
    B.origin + B.scale*curveIn (B.point hi a) = D.t a i := by
  rw [B.point_val,SevenCluster.coord,mul_div_cancel₀ _ B.scale_ne,add_sub_cancel]

theorem SevenCluster.point_injective {i : J} (hi : i ∈ B.group) :
    Function.Injective (B.point hi) := by
  intro a b e
  have eq := B.point_eval hi a
  rw [e,B.point_eval] at eq
  exact congrArg Prod.fst (D.inj (a₁ := (a,i)) (a₂ := (b,i)) eq.symm)

theorem SevenCluster.point_sep {i j : J} (hi : i ∈ B.group) (hj : j ∈ B.group)
    (ne : i ≠ j) (a : Fin 7) :
    ‖curveIn (B.point hi a) - curveIn (B.point hj 0)‖ = 1 := by
  rw [B.point_val,B.point_val]
  have lb : 1 ≤ ‖B.coord 0 i - B.coord 0 j‖ := by
    rw [B.coord_sub,norm_div,le_div_iff₀ B.scale_pos,one_mul]
    exact B.minimum _ _ ne
  apply le_antisymm
  · simpa using (curve_ultra (B.coord a i) 0 (B.coord 0 j)).trans
      (max_le (by simpa using B.coord_bound hi a) (by simpa using B.coord_bound hj 0))
  · have close := B.coord_small a i
    rw [norm_sub_rev] at close
    exact (le_max_iff.mp (lb.trans (curve_ultra _ (B.coord a i) _))).resolve_left close.not_ge

theorem SevenCluster.residue_indices (pu : IsPrimitiveRoot u 7) :
    ∃ z : J → ZMod 7, Set.InjOn z B.group ∧ ∀ i (hi : i ∈ B.group),
      curveMod (B.point hi 0)^7 = algebraMap (ZMod 7) CurveModSeven (z i) ∧
      curveRed (B.point hi 0) = algebraMap (ZMod 7) CurveResidue (z i) := by
  have pick (i) (hi : i ∈ B.group) :=
    curve_field_frobenius pu (x := B.point hi 0) (B.coord_mem i)
  choose f hf using pick
  let z (i : J) : ZMod 7 := if hi : i ∈ B.group then (f i hi).val else 0
  have spec (i) (hi : i ∈ B.group) :
      curveMod (B.point hi 0)^7 = algebraMap (ZMod 7) CurveModSeven (z i) ∧
      curveRed (B.point hi 0) = algebraMap (ZMod 7) CurveResidue (z i) := by
    simpa only [z,dif_pos hi,map_natCast] using hf i hi
  refine ⟨z,?_,spec⟩
  intro i hi j hj e
  by_contra ne
  have same := (spec i hi).2.trans ((congrArg (algebraMap (ZMod 7) CurveResidue) e).trans
    (spec j hj).2.symm)
  rw [←sub_eq_zero,←map_sub,curveRed_zero,map_sub,B.point_sep hi hj ne] at same
  exact (lt_irrefl _) same

end
end A066023.Parametric
