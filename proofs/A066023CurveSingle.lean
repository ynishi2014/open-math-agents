import A066023CurveMixed

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


theorem curve_aeval_field {x u : L} (mem : x ∈ ℚ⟮u⟯) (P : ℚ[X]) :
    aeval x P ∈ ℚ⟮u⟯ := by
  let K := ℚ⟮u⟯
  let t : K := ⟨x,mem⟩
  have h : aeval x P = K.val (aeval t P) := aeval_algHom_apply K.val t P
  rw [h]; exact (aeval t P).property

variable {g h : ℚ[X]} {u x : L} (D : HigherData g h u)

theorem HigherData.separate (mem : x ∈ ℚ⟮u⟯) (gx : aeval x g = u)
    (i : Fin 6) (least : ∀ j, ‖x-D.c i‖ ≤ ‖x-D.c j‖)
    (far : ∀ t ∈ D.extra, ‖x-D.c i‖ < ‖x-t‖) :
    ∀ j, j ≠ i → ‖x-D.c i‖ < ‖D.c j-D.c i‖ := by
  let c := D.c
  have pu := D.pu
  have eq : u-1 = aeval x D.J * ∏ j, (x-c j) := by
    have e := congrArg (aeval x) D.fac
    rw [map_sub,map_one,gx,map_mul,←eval_map_algebraMap,mul_comm,(D.centers u pu).2.2,
      eval_prod] at e
    simpa only [eval_sub,eval_X,eval_C] using e
  have p0 := (curve_pi_pos pu).ne'
  have nz : u-1 ≠ 0 := norm_ne_zero_iff.mp p0
  rw [eq] at nz
  have jm := curve_aeval_field mem D.J
  obtain ⟨k,hk⟩ := curve_field_order pu jm (left_ne_zero_of_mul nz)
  have ex (j) := curve_field_order pu (sub_mem mem (curve_centers_mem D.A j u))
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) j (Finset.mem_univ _))
  choose w hw using ex
  have e : k+∑ j, w j = 1 := by
    have power (s : Finset (Fin 6)) : ∏ j ∈ s, ‖u-1‖^(w j) = ‖u-1‖^(∑ j ∈ s, w j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add₀ p0]
    have norm := congrArg (fun t : L => ‖t‖) eq
    simp only [norm_mul,norm_prod,c,HigherData.c,hk,hw,power,←zpow_add₀ p0] at norm
    exact zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
      (norm.symm.trans (zpow_one _).symm)
  intro j ne
  by_contra! close
  have tie : ‖x-c i‖ = ‖x-c j‖ := le_antisymm (least j) ((curve_ultra _ (c i) _).trans
    (max_le le_rfl (by rw [norm_sub_rev]; exact close)))
  obtain ⟨r,hr⟩ := exponent_transitive i j
  have formula (l : Fin 6) (hl : ‖x-c i‖ = ‖x-c l‖) (t) :
      ‖x-c t‖ = max ‖x-c i‖ ‖c l-c t‖ := by
    apply le_antisymm (by rw [hl]; exact curve_ultra _ _ _)
    refine max_le (least t) ((curve_ultra _ x _).trans ?_)
    rw [norm_sub_rev (c l) x,←hl]; exact max_le (least t) le_rfl
  have per (t) : w (exponentMul r t) = w t := by
    apply zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
    change ‖u-1‖^(w (exponentMul r t)) = ‖u-1‖^(w t)
    have iso := curve_isometry pu D.A r i t
    rw [hr] at iso
    rw [←hw,←hw,formula j tie,formula i rfl t,iso]
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu r)
  have prox : ‖σ x-x‖ ≤ ‖x-c i‖ := by
    apply (curve_ultra _ (c j) _).trans
    rw [norm_sub_rev (c j) x,←tie,←hr]
    unfold c HigherData.c
    rw [←curve_centers_rotate pu D.A r σ su,←map_sub,iso,max_self]
  have rk : diskIndex r ^ k = 1 := by
    apply (curve_rotate_order pu jm k hk r σ su iso).unique
    refine ⟨1,by simp,?_⟩
    rw [Int.cast_one,div_sub_one (left_ne_zero_of_mul nz),norm_div,
      div_lt_iff₀ (norm_pos_iff.mpr (left_ne_zero_of_mul nz)),one_mul,
      ←aeval_algHom_apply,←eval_map_algebraMap,←eval_map_algebraMap]
    let P := D.J.map (algebraMap ℚ L)
    have sp := IsAlgClosed.splits P
    rw [sp.eval_eq_prod_roots,sp.eval_eq_prod_roots,←mul_sub,norm_mul,norm_mul]
    have nn : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr D.nz
    exact mul_lt_mul_of_pos_left (curve_near_prod _ _ _ (fun t ht => prox.trans_lt (far t ht)))
      (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr nn))
  have one : diskIndex r = 1 := by
    calc diskIndex r = diskIndex r ^ (k+∑ i, w i) := by rw [e,zpow_one]
         _ = 1 := by rw [zpow_add₀ (diskIndex_ne r),rk,curve_period_character _ _ per,one_mul]
  exact ne (hr.symm.trans ((by decide : ∀ r i, diskIndex r = 1 → exponentMul r i = i) r i one))

end
end A066023.Parametric
