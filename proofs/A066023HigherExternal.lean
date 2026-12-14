import A066023HigherCover

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherCluster.external (zero : D.v = 0) (pair : B.group.card = 2) (kz : B.k = 0) :
    ∃ x, aeval x g = u ∧ B.far x := by
  let P := D.basePoly-C (u-1)
  have each (j : Fin 6) : (curveOpen P.roots (D.c j) ‖B.outer‖).card = 2 := by
    have size : (D.group ‖B.scale‖ j).card = 2 :=
      (le_antisymm (D.group_le _ _ B.main) (D.group_le _ B.main _)).trans pair
    let E : HigherCluster D := ⟨j,B.scale,B.field,B.large,B.minimum,size.ge⟩
    have ej : E.k = 0 := by
      have e := B.wide_same D.J j
      change (E.wide D.extra).card = (B.wide D.extra).card at e
      rw [B.wide_extra zero pair kz,Multiset.card_zero] at e
      exact Nat.eq_zero_of_le_zero ((E.outer_count _).trans_eq e)
    obtain ⟨N⟩ := disk_models D.base_ne E.origin E.outer E.outer_ne
    obtain ⟨count,sz⟩ := E.outer_pair zero size ej N
    have lt : ‖u-1‖ < ‖N.coeff‖ := by
      rw [sz]
      exact (curve_pi_small D.pu).trans_le ((one_le_inv₀ (pow_pos (curve_pi_pos D.pu) _)).mpr
        (pow_le_one₀ (curve_pi_pos D.pu).le (curve_pi_small D.pu).le))
    have eq := (N.small_shift lt E.outer_ne (D.shift_ne _)).2 0
    rw [map_zero,mul_zero,add_zero] at eq
    exact eq.trans count
  have count := B.wide_sum P.roots
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,pair] at count
  have all : 8 ≤ P.roots.card := by
    rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots]
    unfold P HigherData.basePoly
    rw [natDegree_sub_C,←C_1,natDegree_sub_C,natDegree_map]
    exact D.lo
  by_contra! no
  have eq : P.roots.filter (fun x => ¬ B.far x) = P.roots := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    have e := (mem_roots (D.shift_ne _)).mp hx
    rw [IsRoot,eval_sub,HigherData.basePoly,eval_sub,eval_map_algebraMap,eval_one,
      eval_C,sub_sub_sub_cancel_right,sub_eq_zero] at e
    exact no x e
  rw [eq] at count
  omega

theorem HigherCluster.far_image {x : L} (far : B.far x)
    (a : Fin 6) (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(a.val+1)) (iso : ∀ t, ‖σ t‖ = ‖t‖) :
    B.far (σ x) := by
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective
    (show Function.Injective (exponentMul a) from fun i j => exponent_injective a i j) j
  rw [HigherData.c,←curve_centers_rotate D.pu D.A a σ su,←map_sub,iso]
  exact far i

theorem HigherCluster.foreign_six {x : L} (far : B.far x)
    (gx : aeval x g = u) (R : ℚ[X]) (nz : R ≠ 0) (root : aeval x R = 0) :
    6 ≤ ((R.map (algebraMap ℚ L)).roots.filter B.far).card := by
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
  have eq : (Finset.univ.val.map t).filter B.far = Finset.univ.val.map t := by
    apply Multiset.filter_eq_self.mpr
    intro y hy
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
    exact B.far_image far i _ (su i) (iso i)
  have cnt := Multiset.card_le_card (Multiset.filter_le_filter B.far le)
  rw [eq,Multiset.card_map] at cnt
  exact cnt

end
end A066023.Parametric
