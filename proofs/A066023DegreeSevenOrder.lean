import A066023CurveInertia

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u x : L} {A : ℚ[X]} {q : ℚ}

theorem curve_field_order (pu : IsPrimitiveRoot u 7)
    (mem : x ∈ ℚ⟮u⟯) (nz : x ≠ 0) : ∃ k : ℤ, ‖x‖ = ‖u-1‖^k := by
  obtain ⟨Q,rfl⟩ := curve_member_polynomial pu mem
  exact curve_integer_order pu Q nz

theorem curve_norm_diff_lt {x y : L} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'),
    norm_neg,max_eq_left h.le]

theorem degree_seven_order_sum (pu : IsPrimitiveRoot u 7)
    (q0 : q ≠ 0) (mem : x ∈ ℚ⟮u⟯)
    (eq : u-1 = algebraMap ℚ L q * x * ∏ i, (x - curveCenters A u i)) :
    ∃ (k a : ℤ) (w : Fin 6 → ℤ), ‖x‖ = ‖u-1‖^k ∧
      (∀ i, ‖x - curveCenters A u i‖ = ‖u-1‖^(w i)) ∧ 6*a+k+∑ i, w i = 1 := by
  have p0 := (curve_pi_pos pu).ne'
  have nz : u-1 ≠ 0 := norm_ne_zero_iff.mp p0
  rw [eq] at nz
  obtain ⟨k,hk⟩ := curve_field_order pu mem (right_ne_zero_of_mul (left_ne_zero_of_mul nz))
  obtain ⟨a,ha⟩ := curve_rat_order pu q q0
  have ex (i) := curve_field_order pu (sub_mem mem (curve_centers_mem A i u))
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) i (Finset.mem_univ _))
  choose w hw using ex
  refine ⟨k,a,w,hk,hw,?_⟩
  have power (s : Finset (Fin 6)) : ∏ i ∈ s, ‖u-1‖^(w i) = ‖u-1‖^(∑ i ∈ s, w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ p0]
  have norm := congrArg (fun t : L => ‖t‖) eq
  simp only [norm_mul,norm_prod,ha,hk,hw,power,←zpow_add₀ p0] at norm
  exact zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
    (norm.symm.trans (zpow_one _).symm)

theorem degree_seven_central (pu : IsPrimitiveRoot u 7)
    (q0 : q ≠ 0) (mem : x ∈ ℚ⟮u⟯)
    (eq : u-1 = algebraMap ℚ L q * x * ∏ i, (x - curveCenters A u i))
    (far : ∀ i, ‖x‖ ≤ ‖x-curveCenters A u i‖)
    (rad : ∀ i, ‖curveCenters A u i‖ ≤ ‖x‖) :
    ∃ m : ℤ, ‖x‖ = ‖u-1‖^(6*m+1) := by
  obtain ⟨k,a,w,hk,hw,e⟩ := degree_seven_order_sum pu q0 mem eq
  have all (i) : w i = k := by
    apply zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
    change ‖u-1‖^(w i) = ‖u-1‖^k
    rw [←hw,←hk]
    apply le_antisymm _ (far i)
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_neg]; exact rad i))
  simp only [all,Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul] at e
  exact ⟨-a-k,by rw [hk,show 6*(-a-k)+1=k by omega]⟩

/-- If a cyclotomic point is at least as far from every conjugate as
from the rational root, it cannot be on the common sphere. -/
theorem degree_seven_no_sphere (pu : IsPrimitiveRoot u 7)
    (mem : x ∈ ℚ⟮u⟯) (m : ℤ) (ord : ‖x‖ = ‖u-1‖^(6*m+1))
    (far : ∀ i, ‖x‖ ≤ ‖x-curveCenters A u i‖) (i : Fin 6)
    (eq : ‖curveCenters A u i‖ = ‖x‖) : False := by
  have pos : 0 < ‖x‖ := ord.symm ▸ zpow_pos (curve_pi_pos pu) _
  obtain ⟨a,nz,res⟩ := curve_unit_residue pu (div_mem (curve_centers_mem A i u) mem)
    (by rw [norm_div,eq,div_self pos.ne'])
  obtain ⟨s,rfl⟩ := diskIndex_surj a nz
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu s)
  have rot := curve_rotate_order pu mem _ ord s σ su iso
  rw [zpow_add₀ (diskIndex_ne s),curve_character_six,one_mul,zpow_one] at rot
  have ht := rot.sub res
  obtain ⟨n,hn,lt⟩ := ht
  rw [sub_self] at hn
  have close : ‖σ x/x - curveCenters A u i/x‖ < 1 := by
    have np : ‖(n:ℚ_[7])‖ < 1 :=
      Padic.norm_intCast_lt_one_iff.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hn)
    rw [←PadicAlgCl.norm_extends 7,map_intCast] at np
    simpa using (curve_ultra (σ x/x - curveCenters A u i/x) n 0).trans_lt
      (max_lt lt (by simpa using np))
  rw [←sub_div,norm_div,div_lt_iff₀ pos,one_mul] at close
  obtain ⟨j,hj⟩ := (Finite.surjective_of_injective (f := exponentMul s)
    (fun _ _ => exponent_injective s _ _)) i
  rw [←hj,←curve_centers_rotate pu A s σ su,←map_sub,iso] at close
  exact (far j).not_gt close

end
end A066023.Parametric
