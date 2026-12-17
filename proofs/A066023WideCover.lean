import A066023WideMonic

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue
def WideGrid.far (D : WideGrid g h u) (R : ℝ) (x : L) := ∀ j, R < ‖x-D.c j‖

theorem WideCluster.cover {R : ℝ} (lo : ‖B.scale‖ ≤ R) (hi : R < ‖B.outer‖) (s : Multiset L) :
    ∑ j, (insideRoots s (D.c j) R).card =
      B.group.card*(s.filter (fun x => ¬ (D.far R) x)).card := by
  induction s using Multiset.induction_on with
  | empty => simp [insideRoots]
  | @cons x s ih =>
    let T := Finset.univ.filter (fun j => ‖x-D.c j‖ ≤ R)
    have step (j) : (insideRoots (x ::ₘ s) (D.c j) R).card =
        (insideRoots s (D.c j) R).card + if j ∈ T then 1 else 0 := by
      by_cases h : ‖x-D.c j‖ ≤ R <;> simp [T,insideRoots,h,-norm_div]
    simp only [step,Finset.sum_add_distrib,ih,Finset.sum_boole,Nat.cast_id,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
    by_cases h : (D.far R) x
    · have e : T = ∅ := Finset.eq_empty_of_forall_notMem
        (fun j hj => (h j).not_ge (Finset.mem_filter.mp hj).2)
      simp [h,e]
    obtain ⟨i,mem⟩ : ∃ i, ‖x-D.c i‖ ≤ R := by
      unfold WideGrid.far at h; push Not at h; exact h
    have te : T = D.group R i := by
      ext j
      simp only [T,WideData.group,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro hj
        exact (curve_ultra (D.c j) x (D.c i)).trans (max_le (by rw [norm_sub_rev]; exact hj) mem)
      · intro hj
        exact (curve_ultra x (D.c i) (D.c j)).trans (max_le mem (by rw [norm_sub_rev]; exact hj))
    have eq : T.card = B.group.card := by
      rw [te,←B.outer_gap R lo hi]; exact le_antisymm (D.group_le _ _ _) (D.group_le _ _ _)
    simp [h,eq,mul_add,add_comm]

theorem WideCluster.account (P : ℚ[X]) {R : ℝ} (lo : ‖B.scale‖ ≤ R) (hi : R < ‖B.outer‖) :
    6*(insideRoots (P.map (algebraMap ℚ L)).roots B.origin R).card +
      B.group.card*((P.map (algebraMap ℚ L)).roots.filter (D.far R)).card =
      B.group.card*P.natDegree := by
  have same (j : Fin 6) : (insideRoots (P.map (algebraMap ℚ L)).roots (D.c j) R).card =
      (insideRoots (P.map (algebraMap ℚ L)).roots B.origin R).card := by
    obtain ⟨k,hk⟩ := exponent_transitive j B.main
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
    rw [B.inside _ lo]
    unfold insideRoots WideData.c
    conv_rhs => rw [←curve_rational_roots_map P σ,←hk,←curve_centers_rotate D.pu D.A k σ su,
      Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,←map_sub,iso]
  have e := B.cover lo hi (P.map (algebraMap ℚ L)).roots
  simp only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at e
  rw [e,add_comm,←mul_add,←Multiset.card_add,Multiset.filter_add_not,
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]

theorem WideGrid.far_image (D : WideGrid g h u) {R0 : ℝ} {x : L} (far : D.far R0 x)
    (a : Fin 6) (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(a.val+1)) (iso : ∀ t, ‖σ t‖ = ‖t‖) :
    D.far R0 (σ x) := by
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective
    (show Function.Injective (exponentMul a) from fun i j => exponent_injective a i j) j
  rw [WideData.c,←curve_centers_rotate D.pu D.A a σ su,←map_sub,iso]
  exact far i

theorem WideGrid.foreign_six (D : WideGrid g h u) {R0 : ℝ} {x : L} (far : D.far R0 x)
    (gx : aeval x g = u) (R : ℚ[X]) (nz : R ≠ 0) (root : aeval x R = 0) :
    6 ≤ ((R.map (algebraMap ℚ L)).roots.filter (D.far R0)).card := by
  choose σ su iso using fun i => curve_rotation_exists D.pu (curve_primitive_pow D.pu i)
  let t (i : Fin 6) := σ i x
  have gt (i) : aeval (t i) g = u^(i.val+1) := by
    unfold t; rw [aeval_algHom_apply,gx,su]
  have inj : Function.Injective t := by
    intro i j e
    have gi := gt i
    rw [e,gt] at gi
    have := D.pu.pow_inj (by omega : j.val+1 < 7) (by omega : i.val+1 < 7) gi
    exact Fin.ext (by omega)
  have dv : ∏ i, (X-C (t i)) ∣ R.map (algebraMap ℚ L) := by
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
    intro i
    apply dvd_iff_isRoot.mpr
    unfold t; rw [IsRoot,eval_map_algebraMap,aeval_algHom_apply,root,map_zero]
  have le : Finset.univ.val.map t ≤ (R.map (algebraMap ℚ L)).roots := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr nz) _).mp
    rw [Multiset.map_map]; exact dv
  have eq : (Finset.univ.val.map t).filter (D.far R0) = Finset.univ.val.map t := by
    apply Multiset.filter_eq_self.mpr
    intro y hy
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
    exact D.far_image far i _ (su i) (iso i)
  have cnt := Multiset.card_le_card (Multiset.filter_le_filter (D.far R0) le)
  rw [eq,Multiset.card_map] at cnt
  exact cnt


end
end A066023.Parametric
