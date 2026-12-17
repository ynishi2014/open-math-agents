import A066023WideShape

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u l : L} {D : WideData g h u}

theorem WideData.origin_scale {R : ℝ} (pr : 0 ≤ R) {s : Fin 6}
    (hs : s ∈ D.group R 0) (sep : ‖D.c s-D.c 0‖ = R)
    (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(s.val+1)) (iso : ∀ z, ‖σ z‖ = ‖z‖) :
    ∃ c : L, c ∈ ℚ⟮u⟯ ∧ σ c = c ∧ ‖D.c 0-c‖ = R := by
  obtain ⟨c,cm,fix,near⟩ := D.origin pr hs σ su
  rw [norm_sub_rev] at near
  refine ⟨c,cm,fix,le_antisymm near ?_⟩
  have eq : σ (D.c 0) = D.c s := by
    rw [WideData.c,curve_centers_rotate D.pu D.A s σ su,
      show exponentMul s 0 = s from (by decide : ∀ i, exponentMul i 0 = i) s]
  have dist := iso (D.c 0-c)
  rw [map_sub,eq,fix] at dist
  have t := curve_ultra (D.c s) c (D.c 0)
  rw [sep,dist,norm_sub_rev c,max_self] at t
  exact t

theorem WideData.isolation (M : DiskModel D.basePoly (D.c 0) l)
    (ln : l ≠ 0) (size : ‖M.coeff‖ = ‖u-1‖) (ev : aeval (D.c 0+l) g = u) :
    (D.group ‖l‖ 0).card = 1 := by
  have p := D.group_pos _ (norm_nonneg l) 0
  by_contra ne
  have two : 2 ≤ (D.group ‖l‖ 0).card := by omega
  let b := (D.group ‖l‖ 0).card
  let k := (insideRoots D.extra (D.c 0) ‖l‖).card
  have hb : b = 2 ∨ b = 3 ∨ b = 6 := by
    by_cases gt : 3 < b
    · right; right; unfold b; rw [D.group_full _ _ gt,Finset.card_univ,Fintype.card_fin]
    unfold b at gt ⊢; omega
  let s := wideGenerator b
  have hs : s ∈ D.group ‖l‖ 0 := D.generator two
  have sn : s ≠ 0 := by unfold s wideGenerator; split_ifs <;> decide
  obtain ⟨N⟩ := disk_models (WideData.output_ne (D := D)) (D.c 0) l ln
  have sz := D.separable_size M N ln size (D.separable M ln size ev)
  have sep := wide_separate (D := D) N ln sz hs sn
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu s)
  obtain ⟨c,cm,fix,d⟩ := D.origin_scale (norm_nonneg l) hs sep σ su iso
  let r := D.c 0-c
  have rm : r ∈ ℚ⟮u⟯ := sub_mem (curve_centers_mem D.A 0 u) cm
  have rn : r ≠ 0 := norm_pos_iff.mp (d.symm ▸ norm_pos_iff.mpr ln)
  have cl : ‖c-D.c 0‖ ≤ ‖l‖ := by rw [norm_sub_rev,d]
  obtain ⟨A,ae⟩ := wide_move M D.base_ne ln (r := r) d cl size
  obtain ⟨B,be⟩ := wide_move N (WideData.output_ne (D := D)) ln (r := r) d cl sz
  have deg : (A.poly.map curveRed).natDegree = b+k := by
    rw [A.closed,wide_inside _ d cl,←M.closed,D.group_count M]
  have out : 6*(B.poly.map curveRed).natDegree ≤ 32*b := by
    have z := D.output_bound 0 ‖l‖
    rw [Polynomial.map_sub,Polynomial.map_one] at z
    rw [B.closed,wide_inside _ d cl]
    exact z
  have src : c+r = D.c 0 := by unfold r; rw [add_sub_cancel]
  have gx : aeval (c+r) g = 1 := by rw [src,(D.center _).1]
  have hy : aeval (c+r) h = u := by rw [src,(D.center _).2]; simp
  have a1 : (A.poly.map curveRed).eval 1 = 0 := by
    have ev := A.eval 1
    rw [map_one,mul_one,eval_sub,eval_map_algebraMap,gx,eval_one,sub_self] at ev
    have e := curveIn_inj (((mul_eq_zero.mp ev.symm).resolve_left A.nonzero).trans (map_zero curveIn).symm)
    rw [←map_one curveRed,eval_map,eval₂_at_apply,e,map_zero]
  have b1 : (B.poly.map curveRed).eval 1 = 1 := by
    have v := wide_one D.pu B be 1 (by rwa [map_one,mul_one,eval_map_algebraMap])
    rw [←map_one curveRed,eval_map,eval₂_at_apply,v]
  obtain ⟨n,en⟩ := curve_field_order D.pu rm rn
  let x := curveInt ((D.c 0+l-c)/r) (by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr rn),one_mul,d]
    exact (curve_ultra _ (D.c 0) _).trans (max_le (by rw [add_sub_cancel_left]) d.le))
  exact wide_shape_conflict hb (D.residual_bound 0 _) deg out a1 b1
    (wide_weight_first A D.pu cm rm rn en s σ su iso fix ae)
    (wide_weight_first B D.pu cm rm rn en s σ su iso fix be)
    (wide_residue_first A D.pu cm rm ae) (wide_residue_first B D.pu cm rm be)
    (D.first_divides A B rn ae be x (by rw [curveInt_val,mul_div_cancel₀ _ rn,add_sub_cancel,ev]) gx hy)


end
end A066023.Parametric
