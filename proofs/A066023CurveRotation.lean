import A066023CurveOrder

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

/-- Multiplication of nonzero exponents modulo seven, indexed from zero. -/
def exponentMul (r i : Fin 6) : Fin 6 :=
  ⟨((r.val+1)*(i.val+1))%7 - 1, by omega⟩

theorem exponent_transitive : ∀ i j : Fin 6, ∃ r, exponentMul r i = j := by decide

theorem exponent_injective : ∀ r i j : Fin 6, exponentMul r i = exponentMul r j → i = j := by
  decide

theorem exponent_action {u : L} (pu : IsPrimitiveRoot u 7) (r i : Fin 6) :
    u^((exponentMul r i).val+1) = (u^(r.val+1))^(i.val+1) := by
  have modEq : ∀ r i : Fin 6, (exponentMul r i).val+1 = ((r.val+1)*(i.val+1))%7 := by
    decide
  rw [modEq,←pow_mul]
  generalize (r.val+1)*(i.val+1) = n
  conv_rhs => rw [←Nat.mod_add_div n 7,pow_add,pow_mul,pu.pow_eq_one,one_pow,mul_one]

theorem curve_isometry {u : L} (pu : IsPrimitiveRoot u 7)
    (A : ℚ[X]) (r i j : Fin 6) :
    ‖curveCenters A u (exponentMul r i) - curveCenters A u (exponentMul r j)‖ =
      ‖curveCenters A u i - curveCenters A u j‖ := by
  have h := curve_conjugate_norm (curve_primitive_pow pu r) pu
    (A.comp (X^(i.val+1)) - A.comp (X^(j.val+1)))
  unfold curveCenters
  rw [exponent_action pu,exponent_action pu]
  simpa only [map_sub,aeval_comp,map_pow,aeval_X] using h

/-- Since the sum is 1 modulo 6 no nonidentity rotation preserves all six
orders. Only the six possible rotations are enumerated. -/
theorem curve_no_period (w : Fin 6 → ℤ) (a : ℤ) (e : 6*a + ∑ i, w i = 1)
    (r : Fin 6) (per : ∀ j, w (exponentMul r j) = w j) : r = 0 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at e
  change 6*a + (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + w 5))))) = 1 at e
  fin_cases r
  · rfl
  · rw [show w 3 = w 1 from per 1,
        show w 1 = w 0 from per 0,
        show w 4 = w 5 from per 5,
        show w 5 = w 2 from per 2] at e
    omega
  · rw [show w 4 = w 3 from per 3,
        show w 3 = w 5 from per 5,
        show w 5 = w 1 from per 1,
        show w 1 = w 2 from per 2,
        show w 2 = w 0 from per 0] at e
    omega
  · rw [show w 1 = w 3 from per 3,
        show w 3 = w 0 from per 0,
        show w 5 = w 4 from per 4,
        show w 4 = w 2 from per 2] at e
    omega
  · rw [show w 2 = w 1 from per 1,
        show w 1 = w 5 from per 5,
        show w 5 = w 3 from per 3,
        show w 3 = w 4 from per 4,
        show w 4 = w 0 from per 0] at e
    omega
  · rw [show w 5 = w 0 from per 0,
        show w 4 = w 1 from per 1,
        show w 3 = w 2 from per 2] at e
    omega

theorem curve_ultra (x y z : L) : ‖x-z‖ ≤ max ‖x-y‖ ‖y-z‖ := by
  simpa using norm_add_le_max (x-y) (y-z)

private theorem closest_formula {b : L} {s : Fin 6 → L} {i : Fin 6}
    (least : ∀ j, ‖b-s i‖ ≤ ‖b-s j‖) (j : Fin 6) :
    ‖b-s j‖ = max ‖b-s i‖ ‖s i-s j‖ := by
  apply le_antisymm (curve_ultra _ _ _)
  refine max_le (least j) ((curve_ultra _ b _).trans ?_)
  rw [norm_sub_rev (s i) b]
  exact max_le (least j) le_rfl

theorem curve_unique_closest {u : L} (pu : IsPrimitiveRoot u 7)
    {A : ℚ[X]} {b : L} (w : Fin 6 → ℤ) (a : ℤ)
    (val : ∀ i, ‖b-curveCenters A u i‖ = ‖u-1‖^(w i))
    (e : 6*a + ∑ i, w i = 1) :
    ∃ i, ∀ j, j ≠ i → ‖b-curveCenters A u i‖ < ‖b-curveCenters A u j‖ := by
  let s := curveCenters A u
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => ‖b-s j‖)
    Finset.univ_nonempty
  have least (j) := hi j (Finset.mem_univ j)
  refine ⟨i,?_⟩
  intro j ne
  refine lt_of_le_of_ne (least j) ?_
  intro eq
  have second (k) : ‖b-s j‖ ≤ ‖b-s k‖ := eq ▸ least k
  obtain ⟨r,hr⟩ := exponent_transitive i j
  have per (k) : w (exponentMul r k) = w k := by
    apply zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
    change ‖u-1‖^(w (exponentMul r k)) = ‖u-1‖^(w k)
    rw [←val,←val,closest_formula second,closest_formula least k,eq]
    have iso := curve_isometry pu A r i k
    rw [hr] at iso
    exact congrArg (max ‖b-s j‖) iso
  have r0 := curve_no_period w a e r per
  subst r
  have id : ∀ l : Fin 6, exponentMul 0 l = l := by decide
  exact ne (hr.symm.trans (id i))

end
end A066023.Parametric
