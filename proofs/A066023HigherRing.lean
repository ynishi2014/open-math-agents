import A066023HigherEnlarge

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

abbrev HigherCluster.outer := B.scale/(u-1)
abbrev HigherCluster.wide (s : Multiset L) := curveOpen s B.origin ‖B.outer‖

theorem HigherCluster.outer_ne : B.outer ≠ 0 :=
  div_ne_zero B.scale_ne (sub_ne_zero.mpr (D.pu.ne_one (by decide)))

theorem HigherCluster.outer_mem : B.outer ∈ ℚ⟮u⟯ := div_mem B.field
  (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _))

theorem HigherCluster.outer_eq : ‖B.outer‖ * ‖u-1‖ = ‖B.scale‖ := by
  rw [HigherCluster.outer,norm_div,div_mul_cancel₀ _ (curve_pi_pos D.pu).ne']

theorem HigherCluster.outer_large : ‖B.scale‖ < ‖B.outer‖ :=
  B.outer_eq.symm.trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.mpr B.outer_ne)
    (curve_pi_small D.pu))

theorem HigherCluster.outer_count (s : Multiset L) :
    (insideRoots s B.origin ‖B.scale‖).card ≤ (B.wide s).card :=
  by
    have e : insideRoots s B.origin ‖B.scale‖ = insideRoots (B.wide s) B.origin ‖B.scale‖ := by
      unfold insideRoots HigherCluster.wide curveOpen
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr (fun _ _ => ⟨fun le => ⟨le,le.trans_lt B.outer_large⟩,And.left⟩)
    rw [e]
    exact Multiset.card_le_card (Multiset.filter_le _ _)

theorem HigherCluster.outer_gap (r : ℝ) (low : ‖B.scale‖ ≤ r) (high : r < ‖B.outer‖) :
    D.group r B.main = B.group := by
  ext j
  simp only [HigherCluster.group,HigherData.group,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨fun le => le_of_not_gt fun far => ?_,fun le => le.trans low⟩
  have p := B.scale_pos.trans far
  have gap := curve_field_gap D.pu (div_mem B.field
    (sub_mem (curve_centers_mem D.A j u) (curve_centers_mem D.A B.main u)))
    (by rw [norm_div,div_lt_iff₀ p,one_mul]; exact far)
  rw [norm_div,div_le_iff₀ p,mul_comm] at gap
  rw [HigherCluster.outer,norm_div] at high
  exact (lt_div_iff₀ (curve_pi_pos D.pu)).mp (le.trans_lt high) |>.not_ge gap

theorem HigherCluster.wide_bound (s : Multiset L)
    (inv : ∀ σ : L ≃ₐ[ℚ] L, s.map σ = s) :
    6*(B.wide s).card ≤ s.card*B.group.card := by
  by_cases z : B.wide s = 0
  · simp [z]
  obtain ⟨r,hr,top⟩ := Finset.exists_max_image (B.wide s).toFinset (fun x => ‖x-B.origin‖)
    (Multiset.toFinset_nonempty.mpr z)
  let R := max ‖B.scale‖ ‖r-B.origin‖
  have lt : R < ‖B.outer‖ := max_lt B.outer_large
    (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
  have eq : B.wide s = insideRoots s B.origin R := by
    unfold HigherCluster.wide curveOpen insideRoots
    apply Multiset.filter_congr
    intro x hx
    exact ⟨fun near => (top x (Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨hx,near⟩))).trans (le_max_right _ _),fun le => le.trans_lt lt⟩
  rw [eq,←B.outer_gap R (le_max_left _ _) lt]
  exact D.mass_bound _ _ s inv

theorem HigherCluster.scale_order (N : DiskModel D.basePoly B.origin B.outer) :
    ∃ k : ℤ, ‖N.coeff‖ = ‖u-1‖^k := by
  obtain ⟨j,nz⟩ : ∃ j, (N.poly.map curveRed).coeff j ≠ 0 := by
    by_contra! h
    exact N.nz (by ext j; rw [h,coeff_zero])
  rw [coeff_map,Ne,curveRed_zero] at nz
  have unit := le_antisymm (curveIn_bound _) (le_of_not_gt nz)
  have eq := congrArg (fun T : L[X] => ‖T.coeff j‖) N.scaled
  simp only [coeff_C_mul,coeff_map,norm_mul,unit,mul_one] at eq
  rw [←eq]
  exact curve_field_order D.pu (curve_scale_mem g B.origin_mem B.outer_mem j)
    (norm_ne_zero_iff.mp (eq.symm ▸ norm_ne_zero_iff.mpr N.nonzero))

end
end A066023.Parametric
