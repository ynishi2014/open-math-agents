import A066023CurveHigherAffine

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u : L}

theorem HigherGrid.at_zero (D : HigherGrid g h u) (i : Fin 6) : D.t 0 i = D.c i := by
  exact (D.uniq 0 i _ (by simp [(D.center _).1]) (by simpa using D.pos.le)).symm

theorem HigherGrid.center_mem (D : HigherGrid g h u) (i) : D.t 0 i ∈ ℚ⟮u⟯ := by
  rw [D.at_zero]; exact curve_centers_mem _ _ _

theorem HigherGrid.near (D : HigherGrid g h u) (a i) : ‖D.t a i-D.t 0 i‖ ≤ D.R := by
  rw [D.at_zero]; exact D.nearC a i

theorem HigherGrid.injective (D : HigherGrid g h u) :
    Function.Injective (fun p : Fin 7 × Fin 6 => D.t p.1 p.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  change D.t a i = D.t b j at e
  have gx := D.gt a i
  rw [e,D.gt] at gx
  have eq : a = b := Fin.ext (D.pu.pow_inj b.isLt a.isLt gx).symm
  have ij : i = j := by
    by_contra ne
    apply (D.sep i j ne).not_ge
    apply (curve_ultra _ (D.t b j) _).trans
    rw [norm_sub_rev _ (D.t b j)]
    exact max_le (e ▸ D.nearC a i) (D.nearC b j)
  rw [ij,eq]

structure HigherCluster (D : HigherGrid g h u) where
  main : Fin 6
  scale : L
  field : scale ∈ ℚ⟮u⟯
  large : D.R < ‖scale‖
  minimum : ∀ i j, i ≠ j → ‖scale‖ ≤ ‖D.t 0 i-D.t 0 j‖
  two : 2 ≤ (D.group ‖scale‖ main).card

theorem HigherGrid.cluster (D : HigherGrid g h u) : Nonempty (HigherCluster D) := by
  let S := (Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 ≠ p.2)
  have ne : S.Nonempty := ⟨(0,1),by simp [S]⟩
  obtain ⟨⟨i,j⟩,mem,le⟩ := Finset.exists_min_image S
    (fun p => ‖D.t 0 p.1-D.t 0 p.2‖) ne
  have neq : i ≠ j := (Finset.mem_filter.mp mem).2
  refine ⟨⟨j,D.t 0 i-D.t 0 j,sub_mem (D.center_mem _) (D.center_mem _),
    by rw [D.at_zero,D.at_zero]; exact D.sep i j neq,fun a b n =>
      le (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩),?_⟩⟩
  rw [D.at_zero,D.at_zero]
  exact Finset.one_lt_card.mpr ⟨i,by simp [HigherData.group],j,by simp [HigherData.group],neq⟩

variable {D : HigherGrid g h u} (B : HigherCluster D)

abbrev HigherCluster.origin := D.c B.main
abbrev HigherCluster.group := D.group ‖B.scale‖ B.main
abbrev HigherCluster.k := (insideRoots D.extra B.origin ‖B.scale‖).card

theorem HigherCluster.origin_mem : B.origin ∈ ℚ⟮u⟯ := curve_centers_mem _ _ _

theorem HigherCluster.mem {i} : i ∈ B.group ↔ ‖D.t 0 i-B.origin‖ ≤ ‖B.scale‖ := by
  simp [HigherCluster.group,HigherData.group,D.at_zero,HigherCluster.origin]

theorem HigherCluster.main_mem : B.main ∈ B.group := by
  simp [HigherCluster.group,HigherData.group]

theorem HigherCluster.sizes :
    B.group.card = 2 ∨ B.group.card = 3 ∨ B.group = Finset.univ := by
  have two : 2 ≤ B.group.card := B.two
  by_cases gt : 3 < B.group.card
  · exact Or.inr (.inr (D.group_full _ _ gt))
  omega

theorem HigherCluster.extra_bound : 6*B.k ≤ (g.natDegree-6)*B.group.card := by
  rw [←D.extra_card]
  exact D.mass_bound _ _ _ (curve_rational_roots_map D.J)

theorem HigherCluster.radius_le (pu : IsPrimitiveRoot u 7) :
    D.R / ‖B.scale‖ ≤ ‖u-1‖ := by
  obtain ⟨x,hx,r⟩ := D.radius
  have h := curve_field_gap pu (div_mem hx B.field) (by
    rw [norm_div,r,div_lt_iff₀ (D.pos.trans B.large),one_mul]
    exact B.large)
  rwa [norm_div,r] at h

theorem HigherCluster.scale_pos : 0 < ‖B.scale‖ := D.pos.trans B.large

theorem HigherCluster.scale_ne : B.scale ≠ 0 := norm_pos_iff.mp B.scale_pos

def HigherCluster.coord (a : Fin 7) (i : Fin 6) := (D.t a i - B.origin) / B.scale

theorem HigherCluster.coord_mem (i : Fin 6) :
    B.coord 0 i ∈ ℚ⟮u⟯ := div_mem (sub_mem (D.center_mem i) B.origin_mem) B.field

theorem HigherCluster.coord_sub (a b : Fin 7) (i j : Fin 6) :
    B.coord a i - B.coord b j = (D.t a i - D.t b j)/B.scale := by
  unfold HigherCluster.coord
  rw [←sub_div,sub_sub_sub_cancel_right]

theorem HigherCluster.coord_small (a : Fin 7) (i : Fin 6) :
    ‖B.coord a i - B.coord 0 i‖ < 1 := by
  rw [B.coord_sub,norm_div,div_lt_iff₀ B.scale_pos,one_mul]
  exact (D.near a i).trans_lt B.large

theorem HigherCluster.coord_bound {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) :
    ‖B.coord a i‖ ≤ 1 := by
  unfold HigherCluster.coord
  rw [norm_div,div_le_iff₀ B.scale_pos,one_mul]
  exact (curve_ultra _ (D.t 0 i) _).trans
    (max_le ((D.near a i).trans B.large.le) (B.mem.mp hi))

def HigherCluster.point {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) : CurveO :=
  curveInt _ (B.coord_bound hi a)

theorem HigherCluster.point_val {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) :
    curveIn (B.point hi a) = B.coord a i := rfl

theorem HigherCluster.point_eval {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) :
    B.origin + B.scale*curveIn (B.point hi a) = D.t a i := by
  rw [B.point_val,HigherCluster.coord,mul_div_cancel₀ _ B.scale_ne,add_sub_cancel]

theorem HigherCluster.point_injective {i : Fin 6} (hi : i ∈ B.group) :
    Function.Injective (B.point hi) := by
  intro a b e
  have eq := B.point_eval hi a
  rw [e,B.point_eval] at eq
  exact congrArg Prod.fst (D.injective (a₁ := (a,i)) (a₂ := (b,i)) eq.symm)

theorem HigherCluster.point_sep {i j : Fin 6} (hi : i ∈ B.group) (hj : j ∈ B.group)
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

theorem HigherCluster.residue_indices (pu : IsPrimitiveRoot u 7) :
    ∃ z : Fin 6 → ZMod 7, Set.InjOn z B.group ∧ ∀ i (hi : i ∈ B.group),
      curveMod (B.point hi 0)^7 = algebraMap (ZMod 7) CurveModSeven (z i) ∧
      curveRed (B.point hi 0) = algebraMap (ZMod 7) CurveResidue (z i) := by
  have pick (i) (hi : i ∈ B.group) :=
    curve_field_frobenius pu (x := B.point hi 0) (B.coord_mem i)
  choose f hf using pick
  let z (i : Fin 6) : ZMod 7 := if hi : i ∈ B.group then (f i hi).val else 0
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
