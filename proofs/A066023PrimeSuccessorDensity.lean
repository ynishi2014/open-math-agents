import Mathlib

namespace A066023.PrimeSuccessorDensity

open Polynomial

/-- The polynomial Φ₇(1-X), written with its factors of seven visible. -/
noncomputable def shiftedFiber : ℤ[X] :=
  X^6+C 7*(1-3*X+5*X^2-5*X^3+3*X^4-X^5)

theorem power_fiber_value (b : ℤ) (k : ℕ) :
    (expand ℤ k shiftedFiber).eval b =
        1+(1-b^k)+(1-b^k)^2+(1-b^k)^3+(1-b^k)^4+(1-b^k)^5+(1-b^k)^6 := by
  rw [expand_eval]
  simp [shiftedFiber]
  ring

/-- Φ₇(1-Xᵏ) is Eisenstein at seven for every positive k. -/
theorem power_fiber_irreducible {k : ℕ} (hk : 0 < k) :
    Irreducible ((expand ℤ k shiftedFiber).map (Int.castRingHom ℚ)) := by
  let I : Ideal ℤ := Ideal.span {(7:ℤ)}
  have hp : I.IsPrime := (Ideal.span_singleton_prime (by norm_num : (7:ℤ) ≠ 0)).2 (by norm_num)
  have hf : shiftedFiber.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have hd : shiftedFiber.natDegree = 6 := by unfold shiftedFiber; compute_degree!
  have he : (expand ℤ k shiftedFiber).IsEisensteinAt I := by
    apply (hf.expand hk).isEisensteinAt_of_mem_of_notMem hp.ne_top
    · intro i hi
      rw [natDegree_expand, hd] at hi
      rw [coeff_expand hk]
      split_ifs
      · have hlt : i/k < 6 := (Nat.div_lt_iff_lt_mul hk).mpr hi
        rw [shiftedFiber, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, coeff_C_mul]
        exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
      · exact I.zero_mem
    · rw [coeff_expand hk, if_pos (dvd_zero k), Nat.zero_div, coeff_zero_eq_eval_zero]
      norm_num [shiftedFiber, I, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.expand hk).isPrimitive).mp
  apply he.irreducible hp (hf.expand hk).isPrimitive
  rw [natDegree_expand, hd]
  omega

/-- The five large blocks leave a strict gain when one medium prime is
selected from a block of mass six fifths. -/
theorem medium_prime_gain {r c : ℝ} (hr : 0 < r) (hc : 447/1000 < c)
    (hs : c^2 = 1/5) :
    62/45+r/30 < 6/5-2*r/5+r^2/6+(8/9)*(c+(1-c)*r)^2 := by
  have hlin : 1/30 < (16/9)*(c-c^2)-2/5 := by rw [hs]; linarith
  have hid :
      6/5-2*r/5+r^2/6+(8/9)*(c+(1-c)*r)^2 =
      62/45+((16/9)*(c-c^2)-2/5)*r+r^2/6+(8/9)*((1-c)*r)^2 := by
    nlinarith only [hs]
  rw [hid]
  nlinarith only [mul_pos (sub_pos.mpr hlin) hr, sq_nonneg r, sq_nonneg ((1-c)*r)]

/-- Removing one prime with exponent at most one twentieth from a group
of total exponent one leaves enough common divisibility. -/
theorem unit_group_gain {r : ℝ} (hr : r ≤ 1/20) :
    62/45 < 3/4 + (1-r) := by linarith

theorem successor_exponents :
    (62/45:ℚ)+1/6 = 139/90 ∧ (62/45:ℚ)+1 = 107/45 ∧
    3 < (62/45:ℚ)+10/6 ∧ 3 < (62/45:ℚ)+2 := by norm_num

/-- A small block pays the difference between the cutoffs at two and seven
for every power of the base of exponent at least two. -/
theorem small_block_gain {z k : ℝ} (hk : 2 ≤ k) (hz : z ≤ 1/4) :
    (4/21-1/9)/k < (7/36)*(z-6/7)^2 := by
  have gain : (4/21-1/9)/k ≤ (4/21-1/9)/2 := by
    apply (div_le_iff₀ (by linarith : 0 < k)).mpr
    linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ 12/7-z-1/4 by linarith)
  nlinarith only [gain, hsq]

/-- The two lower exponents for a square of a prime as successor. -/
theorem square_base_exponents :
    (43/42:ℚ)+4/(21*2)=47/42 ∧ (13/7:ℚ)+4/(21*2)=41/21 := by norm_num

end A066023.PrimeSuccessorDensity

#print axioms A066023.PrimeSuccessorDensity.power_fiber_value
#print axioms A066023.PrimeSuccessorDensity.power_fiber_irreducible
#print axioms A066023.PrimeSuccessorDensity.medium_prime_gain
#print axioms A066023.PrimeSuccessorDensity.unit_group_gain
#print axioms A066023.PrimeSuccessorDensity.successor_exponents
#print axioms A066023.PrimeSuccessorDensity.small_block_gain
#print axioms A066023.PrimeSuccessorDensity.square_base_exponents
