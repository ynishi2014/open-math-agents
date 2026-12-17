import A066023WideAffine

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7




variable {g h : ℚ[X]} {u : L}

theorem WideGrid.at_zero (D : WideGrid g h u) (i : Fin 6) : D.t 0 i = D.c i := by
  exact (D.uniq 0 i _ (by simp [(D.center _).1]) (by simpa using D.pos.le)).symm

theorem WideGrid.center_mem (D : WideGrid g h u) (i) : D.t 0 i ∈ ℚ⟮u⟯ := by
  rw [D.at_zero]; exact curve_centers_mem _ _ _

theorem WideGrid.near (D : WideGrid g h u) (a i) : ‖D.t a i-D.t 0 i‖ ≤ D.R := by
  rw [D.at_zero]; exact D.nearC a i

theorem WideGrid.injective (D : WideGrid g h u) :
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

section
variable (D : WideData g h u)
theorem WideData.mean {R : ℝ} (pr : 0 ≤ R) :
    ∃ c : L, c ∈ ℚ⟮u⟯ ∧ (∀ s ∈ D.group R 0, ∀ σ : L ≃ₐ[ℚ] L, σ u = u^(s.val+1) → σ c = c) ∧
      ‖c-D.c 0‖ ≤ R := by
  let T := D.group R 0
  let c := (∑ j ∈ T, D.c j) / (T.card:L)
  refine ⟨c,div_mem (sum_mem fun j _ => curve_centers_mem _ j _) (natCast_mem _ _),?_,?_⟩
  · intro s hs σ su
    have same : T.image (exponentMul s) = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact D.stable hs hj
      · rw [Finset.card_image_of_injective _ (fun _ _ => exponent_injective s _ _)]
    unfold c
    rw [map_div₀,map_natCast,map_sum]
    congr 1
    simp only [WideData.c,curve_centers_rotate D.pu D.A s σ su]
    rw [←Finset.sum_image (f := curveCenters D.A u)
      (show Set.InjOn (exponentMul s) T from fun _ _ _ _ => exponent_injective s _ _),same]
  · have pos : 0 < T.card := D.group_pos _ pr _
    have size : T.card < 7 := (Finset.card_le_univ T).trans_lt (by simp)
    have eq : c-D.c 0 = (∑ j ∈ T, (D.c j-D.c 0))/(T.card:L) := by
      unfold c; rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
        sub_div,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')]
    rw [eq,norm_div,wide_nat_norm pos size,div_one]
    apply norm_sum_le_of_forall_le_of_nonneg pr
    intro j hj
    exact (Finset.mem_filter.mp hj).2


end

structure WideCluster (D : WideGrid g h u) where
  main : Fin 6
  zero : main = 0
  origin : L
  origin_mem : origin ∈ ℚ⟮u⟯
  scale : L
  field : scale ∈ ℚ⟮u⟯
  large : D.R < ‖scale‖
  minimum : ∀ i j, i ≠ j → ‖scale‖ ≤ ‖D.t 0 i-D.t 0 j‖
  two : 2 ≤ (D.group ‖scale‖ main).card
  start : D.c main-origin = scale
  fixed : ∀ s ∈ D.group ‖scale‖ main, ∀ σ : L ≃ₐ[ℚ] L, σ u = u^(s.val+1) → σ origin = origin

theorem WideGrid.cluster (D : WideGrid g h u) : Nonempty (WideCluster D) := by
  let S := (Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 ≠ p.2)
  have ne : S.Nonempty := ⟨(0,1),by simp [S]⟩
  obtain ⟨⟨i,j⟩,mem,le⟩ := Finset.exists_min_image S
    (fun p => ‖D.t 0 p.1-D.t 0 p.2‖) ne
  have neq : i ≠ j := (Finset.mem_filter.mp mem).2
  let R := ‖D.t 0 i-D.t 0 j‖
  have mn (a b) (n : a ≠ b) : R ≤ ‖D.t 0 a-D.t 0 b‖ :=
    le (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)
  have large : D.R < R := by unfold R; rw [D.at_zero,D.at_zero]; exact D.sep i j neq
  have two : 2 ≤ (D.group R 0).card := by
    apply le_trans _ (D.group_le R j 0)
    unfold R; rw [D.at_zero,D.at_zero]
    exact Finset.one_lt_card.mpr ⟨i,by simp [WideData.group],j,by simp [WideData.group],neq⟩
  obtain ⟨c,cm,f,cl⟩ := D.mean (D.pos.trans large).le
  have eq : ‖D.c 0-c‖ = R := by
    rw [norm_sub_rev] at cl
    apply le_antisymm cl
    obtain ⟨s,hs,ns⟩ : ∃ s ∈ D.group R 0, s ≠ 0 := by
      by_contra! h
      have e : D.group R 0 ⊆ {0} := fun a ha => Finset.mem_singleton.mpr (h a ha)
      have := Finset.card_le_card e
      rw [Finset.card_singleton] at this; omega
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu s)
    have m := mn s 0 ns
    rw [D.at_zero,D.at_zero] at m
    have v := iso (D.c 0-c)
    rw [map_sub,f s hs σ su,WideData.c,curve_centers_rotate D.pu D.A s σ su,
      show exponentMul s 0 = s from (by decide : ∀ t, exponentMul t 0 = t) s] at v
    apply m.trans ((curve_ultra _ c _).trans _)
    rw [norm_sub_rev c]
    exact max_le v.le le_rfl
  exact ⟨⟨0,rfl,c,cm,D.c 0-c,sub_mem (curve_centers_mem _ _ _) cm,by rwa [eq],
    by rw [eq]; exact mn,by rw [eq]; exact two,rfl,by rw [eq]; exact f⟩⟩

variable {D : WideGrid g h u} (B : WideCluster D)

abbrev WideCluster.group := D.group ‖B.scale‖ B.main
abbrev WideCluster.k := (insideRoots D.extra (D.c B.main) ‖B.scale‖).card

theorem WideCluster.close : ‖B.origin-D.c B.main‖ = ‖B.scale‖ := by
  rw [norm_sub_rev,B.start]

theorem WideCluster.inside (s : Multiset L) {R : ℝ} (le : ‖B.scale‖ ≤ R) :
    insideRoots s B.origin R = insideRoots s (D.c B.main) R := by
  unfold insideRoots
  apply Multiset.filter_congr
  intro x _
  constructor
  · exact fun h => (curve_ultra _ B.origin _).trans (max_le h (B.close.le.trans le))
  · exact fun h => (curve_ultra _ (D.c B.main) _).trans (max_le h (by rw [B.start]; exact le))

theorem WideCluster.mem {i} : i ∈ B.group ↔ ‖D.t 0 i-B.origin‖ ≤ ‖B.scale‖ := by
  simp only [WideCluster.group,WideData.group,Finset.mem_filter,Finset.mem_univ,true_and,D.at_zero]
  constructor
  · exact fun h => (curve_ultra _ (D.c B.main) _).trans (max_le h (by rw [B.start]))
  · exact fun h => (curve_ultra _ B.origin _).trans (max_le h B.close.le)

theorem WideCluster.main_mem : B.main ∈ B.group := by
  simp [WideCluster.group,WideData.group]

theorem WideCluster.sizes :
    B.group.card = 2 ∨ B.group.card = 3 ∨ B.group = Finset.univ := by
  have two : 2 ≤ B.group.card := B.two
  by_cases gt : 3 < B.group.card
  · exact Or.inr (.inr (D.group_full _ _ gt))
  omega

theorem WideCluster.extra_bound : 6*B.k ≤ (g.natDegree-6)*B.group.card := by
  rw [←D.extra_card]
  exact D.mass_bound _ _ _ (curve_rational_roots_map D.J)

theorem WideCluster.radius_le (pu : IsPrimitiveRoot u 7) :
    D.R / ‖B.scale‖ ≤ ‖u-1‖ := by
  obtain ⟨x,hx,r⟩ := D.radius
  have h := curve_field_gap pu (div_mem hx B.field) (by
    rw [norm_div,r,div_lt_iff₀ (D.pos.trans B.large),one_mul]
    exact B.large)
  rwa [norm_div,r] at h

theorem WideCluster.scale_pos : 0 < ‖B.scale‖ := D.pos.trans B.large

theorem WideCluster.scale_ne : B.scale ≠ 0 := norm_pos_iff.mp B.scale_pos

def WideCluster.coord (a : Fin 7) (i : Fin 6) := (D.t a i - B.origin) / B.scale

theorem WideCluster.coord_mem (i : Fin 6) :
    B.coord 0 i ∈ ℚ⟮u⟯ := div_mem (sub_mem (D.center_mem i) B.origin_mem) B.field

theorem WideCluster.coord_sub (a b : Fin 7) (i j : Fin 6) :
    B.coord a i - B.coord b j = (D.t a i - D.t b j)/B.scale := by
  unfold WideCluster.coord
  rw [←sub_div,sub_sub_sub_cancel_right]

theorem WideCluster.coord_small (a : Fin 7) (i : Fin 6) :
    ‖B.coord a i - B.coord 0 i‖ < 1 := by
  rw [B.coord_sub,norm_div,div_lt_iff₀ B.scale_pos,one_mul]
  exact (D.near a i).trans_lt B.large

theorem WideCluster.coord_bound {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) :
    ‖B.coord a i‖ ≤ 1 := by
  unfold WideCluster.coord
  rw [norm_div,div_le_iff₀ B.scale_pos,one_mul]
  exact (curve_ultra _ (D.t 0 i) _).trans
    (max_le ((D.near a i).trans B.large.le) (B.mem.mp hi))

def WideCluster.point {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) : CurveO :=
  curveInt _ (B.coord_bound hi a)

theorem WideCluster.point_val {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) :
    curveIn (B.point hi a) = B.coord a i := rfl

theorem WideCluster.point_eval {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7) :
    B.origin + B.scale*curveIn (B.point hi a) = D.t a i := by
  rw [B.point_val,WideCluster.coord,mul_div_cancel₀ _ B.scale_ne,add_sub_cancel]

theorem WideCluster.point_injective {i : Fin 6} (hi : i ∈ B.group) :
    Function.Injective (B.point hi) := by
  intro a b e
  have eq := B.point_eval hi a
  rw [e,B.point_eval] at eq
  exact congrArg Prod.fst (D.injective (a₁ := (a,i)) (a₂ := (b,i)) eq.symm)

theorem WideCluster.point_sep {i j : Fin 6} (hi : i ∈ B.group) (hj : j ∈ B.group)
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

theorem WideCluster.residue_indices (pu : IsPrimitiveRoot u 7) :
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
