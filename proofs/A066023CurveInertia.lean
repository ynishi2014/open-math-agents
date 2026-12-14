import A066023DegreeSevenRoots

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u x : L} {a : F}

theorem curve_unit_residue (pu : IsPrimitiveRoot u 7) (mem : x ∈ ℚ⟮u⟯)
    (unit : ‖x‖ = 1) : ∃ a : F, a ≠ 0 ∧ PrimeResidue x a := by
  obtain ⟨n,hn⟩ := curve_field_residue pu mem unit.le
  refine ⟨n.val,?_,n.val,by simp,by simpa using hn.trans_lt (curve_pi_small pu)⟩
  intro e
  have z := (ZMod.natCast_eq_zero_iff ..).mp e
  have : n.val = 0 := Nat.eq_zero_of_dvd_of_lt z n.isLt
  rw [this,Nat.cast_zero,sub_zero,unit] at hn
  exact (curve_pi_small pu).not_ge hn

theorem PrimeResidue.pow (r : PrimeResidue x a) (n : ℕ) : PrimeResidue (x^n) (a^n) := by
  induction n with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul r

theorem PrimeResidue.zpow (pu : IsPrimitiveRoot u 7) (mem : x ∈ ℚ⟮u⟯)
    (unit : ‖x‖ = 1) (r : PrimeResidue x a) (n : ℤ) : PrimeResidue (x^n) (a^n) := by
  cases n with
  | ofNat n => simpa using r.pow n
  | negSucc n =>
    obtain ⟨b,_,rb⟩ := curve_unit_residue pu (inv_mem mem) (by rw [norm_inv,unit,inv_one])
    have e : a*b = 1 := (r.mul rb).unique ⟨1,by simp,by
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero))]; simp⟩
    have : b = a⁻¹ := eq_inv_of_mul_eq_one_right e
    subst b
    simpa using rb.pow (n+1)

/-- Leading term of a cyclotomic element under a rotation. -/
theorem curve_rotate_order (pu : IsPrimitiveRoot u 7) (mem : x ∈ ℚ⟮u⟯)
    (k : ℤ) (order : ‖x‖ = ‖u-1‖^k)
    (s : Fin 6) (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(s.val+1))
    (iso : ∀ t : L, ‖σ t‖ = ‖t‖) :
    PrimeResidue (σ x/x) (diskIndex s ^ k) := by
  let p := u-1
  have pk : p ∈ ℚ⟮u⟯ := sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _)
  have nz : p ≠ 0 := norm_pos_iff.mp (curve_pi_pos pu)
  have sp : σ p = u^(s.val+1)-1 := by unfold p; rw [map_sub,su,map_one]
  have r : PrimeResidue (σ p/p) (diskIndex s) := by
    rw [sp]; simpa [diskIndex] using curve_residue_power pu (s.val+1)
  have mk : σ p ∈ ℚ⟮u⟯ := by
    rw [sp]
    exact sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) _) (one_mem _)
  have rk := r.zpow pu (div_mem mk pk)
    (by rw [norm_div,iso,div_self (norm_ne_zero_iff.mpr nz)]) k
  let y := x/p^k
  have yu : ‖y‖ = 1 := by
    unfold y p
    rw [norm_div,norm_zpow,←order,div_self (by rw [order]; exact (zpow_pos (curve_pi_pos pu) _).ne')]
  obtain ⟨n,near⟩ := curve_field_residue pu (div_mem mem (zpow_mem pk k)) yu.le
  have close : ‖σ y-y‖ < 1 := by
    apply (curve_ultra _ n.val _).trans_lt
    rw [←map_natCast σ,←map_sub,iso,map_natCast,norm_sub_rev (n.val:L) y,max_self]
    exact near.trans_lt (curve_pi_small pu)
  have yr : PrimeResidue (σ y/y) 1 := by
    refine ⟨1,by simp,?_⟩
    rw [Int.cast_one,div_sub_one (norm_ne_zero_iff.mp (by rw [yu]; exact one_ne_zero)),
        norm_div,yu,div_one]
    exact close
  have e : x = y*p^k := (div_mul_cancel₀ x (zpow_ne_zero k nz)).symm
  rw [e,map_mul,map_zpow₀,mul_div_mul_comm,←div_zpow]
  simpa only [one_mul] using yr.mul rk

theorem curve_period_character (w : Fin 6 → ℤ) (r : Fin 6)
    (per : ∀ i, w (exponentMul r i) = w i) :
    diskIndex r ^ (∑ i, w i) = 1 := by
  have nz := diskIndex_ne r
  have fac (s : Finset (Fin 6)) :
      diskIndex r ^ (∑ i ∈ s, w i) = ∏ i ∈ s, diskIndex r ^ (w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ nz,ih]
  let f := fun i => diskIndex i ^ (w i)
  have nf : ∏ i, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => zpow_ne_zero _ (diskIndex_ne i))
  have e : ∏ i, f (exponentMul r i) = ∏ i, f i :=
    Equiv.prod_comp (Equiv.ofBijective (exponentMul r)
      ⟨fun _ _ => exponent_injective r _ _,Finite.surjective_of_injective (fun _ _ => exponent_injective r _ _)⟩) f
  apply mul_right_cancel₀ nf
  rw [fac,←Finset.prod_mul_distrib,one_mul,←e]
  exact Finset.prod_congr rfl (fun i _ => by unfold f; rw [per,diskIndex_mul,mul_zpow])

theorem curve_character_six (s : Fin 6) (a : ℤ) : diskIndex s ^ (6*a) = 1 := by
  have e : diskIndex s ^ (6:ℤ) = 1 := (by decide : ∀ i, diskIndex i ^ (6:ℤ) = 1) s
  rw [zpow_mul,e,one_zpow]

theorem curve_centers_mem (A : ℚ[X]) (i : Fin 6) (u : L) :
    curveCenters A u i ∈ ℚ⟮u⟯ :=
  by
    let K := ℚ⟮u⟯
    let t : K := ⟨u^(i.val+1),pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) _⟩
    have e : curveCenters A u i = K.val (aeval t A) := aeval_algHom_apply K.val t A
    rw [e]; exact (aeval t A).property

theorem curve_centers_rotate (pu : IsPrimitiveRoot u 7) (A : ℚ[X]) (r : Fin 6)
    (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(r.val+1)) (i : Fin 6) :
    σ (curveCenters A u i) = curveCenters A u (exponentMul r i) := by
  unfold curveCenters
  rw [←aeval_algHom_apply,map_pow,su,exponent_action pu]

end
end A066023.Parametric
