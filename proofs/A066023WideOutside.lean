import A066023WideHigh

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L} (D : WideData g h u)

def WideData.outside (R : ℝ) (x : L) := ∀ j, R ≤ ‖x-D.c j‖

theorem WideData.open_sum {R : ℝ} (sep : ∀ i j, i ≠ j → R ≤ ‖D.c i-D.c j‖) (s : Multiset L) :
    ∑ j, (curveOpen s (D.c j) R).card =
      (s.filter (fun x => ¬ (D.outside R) x)).card := by
  induction s using Multiset.induction_on with
  | empty => simp [curveOpen]
  | @cons x s ih =>
    let T := Finset.univ.filter (fun j => ‖x-D.c j‖ < R)
    have step (j) : (curveOpen (x ::ₘ s) (D.c j) R).card =
        (curveOpen s (D.c j) R).card + if j ∈ T then 1 else 0 := by
      by_cases h : ‖x-D.c j‖ < R <;> simp [T,curveOpen,h,-norm_div]
    simp only [step,Finset.sum_add_distrib,ih,Finset.sum_boole,Nat.cast_id,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
    by_cases h : (D.outside R) x
    · have e : T = ∅ := Finset.eq_empty_of_forall_notMem
        (fun j hj => (h j).not_gt (Finset.mem_filter.mp hj).2)
      simp [h,e]
    obtain ⟨i,hi⟩ : ∃ i, ‖x-D.c i‖ < R := by
      unfold WideData.outside at h; push Not at h; exact h
    have te : T = {i} := by
      ext j
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hj
        by_contra ne
        exact (sep j i ne).not_gt ((curve_ultra _ x _).trans_lt
          (max_lt (by rw [norm_sub_rev]; exact hj) hi))
      · rintro rfl; exact hi
    simp [h,te,add_comm]

theorem WideData.open_same (P : ℚ[X]) (i j : Fin 6) (r : ℝ) :
    (curveOpen (P.map (algebraMap ℚ L)).roots (D.c j) r).card =
      (curveOpen (P.map (algebraMap ℚ L)).roots (D.c i) r).card := by
  obtain ⟨k,rfl⟩ := exponent_transitive j i
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
  unfold curveOpen WideData.c
  conv_rhs => rw [←curve_rational_roots_map P σ,←curve_centers_rotate D.pu D.A k σ su,
    Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def,←map_sub,iso]

theorem WideData.open_account (P : ℚ[X]) (i : Fin 6) {R : ℝ}
    (sep : ∀ a b, a ≠ b → R ≤ ‖D.c a-D.c b‖) :
    ((P.map (algebraMap ℚ L)).roots.filter (D.outside R)).card +
      6*(curveOpen (P.map (algebraMap ℚ L)).roots (D.c i) R).card = P.natDegree := by
  have e := D.open_sum sep (P.map (algebraMap ℚ L)).roots
  simp only [fun j => D.open_same P i j R,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at e
  rw [e,←Multiset.card_add,Multiset.filter_add_not,
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]

theorem WideData.far_image {R0 : ℝ} {x : L} (far : D.outside R0 x)
    (a : Fin 6) (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(a.val+1)) (iso : ∀ t, ‖σ t‖ = ‖t‖) :
    D.outside R0 (σ x) := by
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective
    (show Function.Injective (exponentMul a) from fun i j => exponent_injective a i j) j
  rw [WideData.c,←curve_centers_rotate D.pu D.A a σ su,←map_sub,iso]
  exact far i

theorem WideData.foreign_six {R0 : ℝ} {x : L} (far : D.outside R0 x)
    (gx : aeval x g = u) (R : ℚ[X]) (nz : R ≠ 0) (root : aeval x R = 0) :
    6 ≤ ((R.map (algebraMap ℚ L)).roots.filter (D.outside R0)).card := by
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
  have eq : (Finset.univ.val.map t).filter (D.outside R0) = Finset.univ.val.map t := by
    apply Multiset.filter_eq_self.mpr
    intro y hy
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
    exact D.far_image far i _ (su i) (iso i)
  have cnt := Multiset.card_le_card (Multiset.filter_le_filter (D.outside R0) le)
  rw [eq,Multiset.card_map] at cnt
  exact cnt


end
end A066023.Parametric
