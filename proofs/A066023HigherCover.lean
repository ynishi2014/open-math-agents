import A066023HigherWideOutput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

def HigherCluster.far (x : L) := ∀ j, ‖B.outer‖ ≤ ‖x-D.c j‖

theorem HigherCluster.wide_sum (s : Multiset L) :
    ∑ j, (curveOpen s (D.c j) ‖B.outer‖).card =
      B.group.card*(s.filter (fun x => ¬ B.far x)).card := by
  induction s using Multiset.induction_on with
  | empty => simp [curveOpen]
  | @cons x s ih =>
    let T := Finset.univ.filter (fun j => ‖x-D.c j‖ < ‖B.outer‖)
    have step (j) : (curveOpen (x ::ₘ s) (D.c j) ‖B.outer‖).card =
        (curveOpen s (D.c j) ‖B.outer‖).card + if j ∈ T then 1 else 0 := by
      by_cases h : ‖x-D.c j‖ < ‖B.outer‖ <;> simp [T,curveOpen,h,-norm_div]
    simp only [step,Finset.sum_add_distrib,ih,Finset.sum_boole,Nat.cast_id,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
    by_cases h : B.far x
    · have e : T = ∅ := Finset.eq_empty_of_forall_notMem
        (fun j hj => (h j).not_gt (Finset.mem_filter.mp hj).2)
      simp [h,e]
    obtain ⟨i,hi⟩ : ∃ i, ‖x-D.c i‖ < ‖B.outer‖ := by
      unfold HigherCluster.far at h; push Not at h; exact h
    have te : T = D.group ‖B.scale‖ i := by
      ext j
      simp only [T,HigherData.group,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro hj
        have le := (curve_ultra (D.c j) x (D.c i)).trans_lt
          (max_lt (by rw [norm_sub_rev]; exact hj) hi)
        by_contra! gt
        have pos := B.scale_pos.trans gt
        have gap := curve_field_gap D.pu (div_mem B.field
          (sub_mem (curve_centers_mem D.A j u) (curve_centers_mem D.A i u)))
          (by rw [norm_div,div_lt_iff₀ pos,one_mul]; exact gt)
        rw [norm_div,div_le_iff₀ pos,mul_comm] at gap
        rw [HigherCluster.outer,norm_div,lt_div_iff₀ (curve_pi_pos D.pu)] at le
        exact le.not_ge gap
      · intro le
        apply (curve_ultra _ (D.c i) _).trans_lt
        rw [norm_sub_rev (D.c i)]
        exact max_lt hi (le.trans_lt B.outer_large)
    have eq : T.card = B.group.card := by
      rw [te]; exact le_antisymm (D.group_le _ _ _) (D.group_le _ _ _)
    simp [h,eq,mul_add,add_comm]

theorem HigherCluster.wide_same (P : ℚ[X]) (i : Fin 6) :
    (curveOpen (P.map (algebraMap ℚ L)).roots (D.c i) ‖B.outer‖).card =
      (B.wide (P.map (algebraMap ℚ L)).roots).card := by
  obtain ⟨k,hk⟩ := exponent_transitive i B.main
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
  unfold HigherCluster.wide HigherCluster.origin curveOpen HigherData.c
  conv_rhs => rw [←curve_rational_roots_map P σ,←hk,←curve_centers_rotate D.pu D.A k σ su,
    Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def,←map_sub,iso]

theorem HigherCluster.wide_total (P : ℚ[X]) :
    6*(B.wide (P.map (algebraMap ℚ L)).roots).card =
      B.group.card*((P.map (algebraMap ℚ L)).roots.filter (fun x => ¬ B.far x)).card := by
  simpa only [B.wide_same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    using B.wide_sum (P.map (algebraMap ℚ L)).roots

theorem HigherCluster.wide_extra (zero : D.v = 0) (pair : B.group.card = 2) (kz : B.k = 0) :
    B.wide D.extra = 0 := by
  obtain ⟨N⟩ := disk_models D.base_ne B.origin B.outer B.outer_ne
  have e := (B.outer_pair zero pair kz N).1
  rw [D.roots,HigherCluster.wide,curveOpen,Multiset.filter_add,Multiset.card_add] at e
  have le := B.outer_count (Finset.univ.val.map D.c)
  have cnt : (insideRoots (Finset.univ.val.map D.c) B.origin ‖B.scale‖).card = 2 := by
    rw [insideRoots,Multiset.filter_map,Multiset.card_map]; exact pair
  rw [cnt] at le
  apply Multiset.card_eq_zero.mp
  unfold HigherCluster.wide curveOpen at le ⊢
  omega

end
end A066023.Parametric
