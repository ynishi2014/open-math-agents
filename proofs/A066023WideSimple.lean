import A066023WideIsolation

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}

theorem WideData.simple (D : WideData g h u) :
    ∃ (i : Fin 6) (l : L) (_ : l ∈ ℚ⟮u⟯) (_ : l ≠ 0) (M : DiskModel D.basePoly (D.c i) l),
      ‖M.coeff‖ = ‖u-1‖ ∧ (M.poly.map curveRed).natDegree = 1 ∧
      (∀ j, j ≠ i → ‖l‖ < ‖D.c j-D.c i‖) ∧ (∀ t ∈ D.extra, ‖l‖ < ‖t-D.c i‖) := by
  obtain ⟨l,ln,M,size,ev,_⟩ := D.first_disk 0
  have one := D.isolation M ln size ev
  have empty : (insideRoots D.extra (D.c 0) ‖l‖).card = 0 := by
    have := D.residual_bound 0 ‖l‖; omega
  have deg := D.group_count M
  rw [one,empty,add_zero] at deg
  have top := leadingCoeff_ne_zero.mpr M.nz
  unfold leadingCoeff at top
  rw [deg,coeff_map,Ne,curveRed_zero] at top
  have eq := congrArg (fun Q : L[X] => ‖Q.coeff 1‖) M.scaled
  simp only [coeff_C_mul,coeff_map,norm_mul,size,
    le_antisymm (curveIn_bound _) (le_of_not_gt top),mul_one] at eq
  rw [wide_scale_coeff,norm_mul,norm_pow] at eq
  have nz := left_ne_zero_of_mul (eq.trans_ne (curve_pi_pos D.pu).ne')
  obtain ⟨a,ha⟩ := curve_field_order D.pu
    (curve_scale_mem g (curve_centers_mem D.A 0 u) (one_mem _) 1) (norm_ne_zero_iff.mp nz)
  have line : ‖l‖^1 = ‖u-1‖^(1-a : ℤ) := by
    rw [zpow_sub₀ (curve_pi_pos D.pu).ne',zpow_one,←ha,eq_div_iff nz,mul_comm]
    exact eq
  rw [pow_one] at line
  let r := (u-1)^(1-a : ℤ)
  have mem : r ∈ ℚ⟮u⟯ := zpow_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _)) _
  have same : ‖r‖ = ‖l‖ := by unfold r; rw [norm_zpow,line]
  obtain ⟨N,n⟩ := wide_move M D.base_ne ln same (z := D.c 0) (by simp) size
  refine ⟨0,r,mem,norm_pos_iff.mp (same.symm ▸ norm_pos_iff.mpr ln),N,by rw [n],?_,?_,?_⟩
  · rw [N.closed,wide_inside (c := D.c 0) _ same (by simp),←M.closed,deg]
  · intro j nj
    rw [same]
    by_contra! le
    have big : 1 < (D.group ‖l‖ 0).card :=
      Finset.one_lt_card.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩,0,by simp [WideData.group],nj⟩
    omega
  · intro t ht
    rw [same]
    by_contra! le
    have m : t ∈ insideRoots D.extra (D.c 0) ‖l‖ := Multiset.mem_filter.mpr ⟨ht,le⟩
    rw [Multiset.card_eq_zero.mp empty] at m
    exact Multiset.notMem_zero _ m

variable (D : WideData g h u)
theorem WideData.radius_gap (i : Fin 6) {l : L} (lm : l ∈ ℚ⟮u⟯)
    (sep : ∀ j, j ≠ i → ‖l‖ < ‖D.c j-D.c i‖) (j) (ne : j ≠ i) :
    ‖l‖/‖u-1‖ ≤ ‖D.c j-D.c i‖ := by
  have p := (norm_nonneg _).trans_lt (sep j ne)
  have e := curve_field_gap D.pu
    (div_mem lm (sub_mem (curve_centers_mem D.A j u) (curve_centers_mem D.A i u)))
    (by rw [norm_div,div_lt_iff₀ p,one_mul]; exact sep j ne)
  rw [norm_div,div_le_iff₀ p,mul_comm] at e
  exact (div_le_iff₀ (curve_pi_pos D.pu)).mpr e



end
end A066023.Parametric
