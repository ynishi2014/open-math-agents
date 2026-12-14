import Mathlib

namespace A066023.SexticPowerBoundary

/-- Substitution by a coordinate with the same reduction preserves the marked
Hermite moduli in characteristic seven. -/
theorem preserves_marked_modulus {R : Type*} [CommRing R] [CharP R 7]
    (z u a : R) (k g : ℕ) (hg : g ≤ 7) (hu : u^g = 0) :
    ((z+u)^7-a)^k = (z^7-a)^k := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h : u^7 = 0 := pow_eq_zero_of_le hg hu
  rw [add_pow_char, h, add_zero]

/-- Degree accounting for the implicit-coordinate Taylor recursion, with
l powers of pi and i differentiated factors in the coefficient of order n. -/
theorem implicit_degree (g n i l : ℤ) :
    (2*g+l-i) + (2*(n-l)-i)*(2*g-1) + (n-l+i) + (2*l+i-2)*(2*g-1) =
      (2*n-1)*(2*g-1)+n+1 := by ring

open Polynomial in
/-- Hermite vanishing at distinct centers counts all seven times k conditions
at each center, even if the modulus is inseparable. -/
theorem marked_degree {K : Type*} [Field K] (s : Finset K) (k : ℕ)
    (A : K[X]) (hA : A ≠ 0) (hv : ∀ a ∈ s, (X^7 - C a)^k ∣ A) :
    s.card * (k * 7) ≤ A.natDegree := by
  classical
  have hp : (∏ a ∈ s, (X^7 - C a)^k) ∣ A := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) hv
    have h := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    have hc := h.map (compRingHom (X^7))
    exact (show IsCoprime (X^7 - C a) (X^7 - C b) by
      simpa [coe_compRingHom_apply, sub_comp] using hc).pow
  have hd := natDegree_le_of_dvd hp hA
  rw [natDegree_prod_of_monic _ _ (fun a _ => (monic_X_pow_sub_C a (by decide : 7 ≠ 0)).pow k)] at hd
  simpa [natDegree_pow, natDegree_X_pow_sub_C] using hd

theorem selector_bounds (k : ℤ) :
    (4 ≤ k → 9*k-1+(2*2-1)*(2*3-1)+2*(1+1) < 2*7*k) ∧
    (7 ≤ k → 18*k-1+(2*5-1)*(2*6-1)+5*(2+1) < 5*7*k) := by omega

end A066023.SexticPowerBoundary

#print axioms A066023.SexticPowerBoundary.preserves_marked_modulus
#print axioms A066023.SexticPowerBoundary.implicit_degree
#print axioms A066023.SexticPowerBoundary.marked_degree
#print axioms A066023.SexticPowerBoundary.selector_bounds
