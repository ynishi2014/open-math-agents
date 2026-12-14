import A066023CurveOnePole

namespace A066023.Parametric
open Polynomial
noncomputable section

/-- Every rational parameter giving an integral input has denominator
dividing the same positive integer, independently of the input value. -/
theorem curve_fixed_denominator {g : ℚ[X]} (pos : 0 < g.natDegree) :
    ∃ L : ℤ, 0 < L ∧ ∀ z : ℚ, ∀ n : ℤ, g.eval z = n → ∃ t : ℤ, z = (t : ℚ) / L := by
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨b, hb, (e : P.map (algebraMap ℤ ℚ) = _)⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  have b0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at e
  have deg : 0 < P.natDegree := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) P, e,
      natDegree_C_mul (by change (b : ℚ) ≠ 0; exact_mod_cast b0)]
    exact pos
  have lp : 0 < |P.leadingCoeff| :=
    abs_pos.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt deg))
  refine ⟨|P.leadingCoeff|, lp, ?_⟩
  intro z n hz
  have root : aeval z (P - C (b*n)) = 0 := by
    rw [map_sub, aeval_C, aeval_def, ← eval_map, e, eval_mul, eval_C, hz]
    simp
  have dvd := den_dvd_of_is_root root
  rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp deg))] at dvd
  have ad : (IsFractionRing.den ℤ z : ℤ) ∣ |P.leadingCoeff| := by
    rcases abs_choice P.leadingCoeff with h|h
    · rwa [h]
    · rwa [h, dvd_neg]
  obtain ⟨s, hs⟩ := ad
  refine ⟨IsFractionRing.num ℤ z * s, (eq_div_iff (by exact_mod_cast lp.ne')).mpr ?_⟩
  have dd : (IsFractionRing.den ℤ z : ℤ) ≠ 0 :=
    nonZeroDivisors.ne_zero (IsFractionRing.den ℤ z).property
  have zz : z * ((IsFractionRing.den ℤ z : ℤ) : ℚ) = IsFractionRing.num ℤ z :=
    (eq_div_iff (by exact_mod_cast dd)).mp (IsFractionRing.mk'_num_den' ℤ z).symm
  rw [hs, Int.cast_mul, ← mul_assoc, zz, Int.cast_mul]

/-- Clear the values of a second polynomial on the resulting lattice. -/
private theorem curve_clear_values (q : ℚ[X]) {L : ℤ} (lp : 0 < L) :
    ∃ D : ℤ, 0 < D ∧ ∀ t : ℤ, ∃ u : ℤ, D * q.eval ((t : ℚ) / L) = (u : ℚ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, ha, xa⟩ := hp
    obtain ⟨B, hb, xb⟩ := hq
    refine ⟨A*B, mul_pos ha hb, fun t => ?_⟩
    obtain ⟨a, at'⟩ := xa t
    obtain ⟨b, bt⟩ := xb t
    refine ⟨B*a+A*b, ?_⟩
    rw [eval_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, ← at', ← bt]
    ring
  | monomial i c =>
    refine ⟨(c.den : ℤ) * L^i, mul_pos (by exact_mod_cast c.den_pos) (pow_pos lp _),
      fun t => ⟨c.num * t^i, ?_⟩⟩
    rw [eval_monomial, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_pow, ← Rat.mul_den_eq_num]
    have nz : (L : ℚ) ≠ 0 := by exact_mod_cast lp.ne'
    rw [div_pow]
    field_simp

open Filter in
/-- Integer quotients at unbounded parameters in a fixed rational lattice
force exact division. A nonzero remainder would make |q / r| unbounded,
whereas at the given points it is zero or D divided by a nonzero integer. -/
theorem curve_dvd_of_unbounded_quotients {p q : ℚ[X]} {L : ℤ} (lp : 0 < L) (nq : q ≠ 0)
    (points : ∀ B : ℚ, ∃ t k : ℤ, let z := (t : ℚ)/L
      B < |z| ∧ p.eval z = q.eval z * k) : q ∣ p := by
  apply EuclideanDomain.mod_eq_zero.mp
  by_contra nz
  let r := p % q
  have small : r.degree < q.degree := degree_mod_lt p nq
  obtain ⟨D, dp, clears⟩ := curve_clear_values (p/q) lp
  have dp' : 0 < (D : ℚ) := by exact_mod_cast dp
  obtain ⟨a, ha⟩ := eventually_atTop.1
    ((q.abs_div_tendsto_atTop_atTop_of_degree_gt r small nz).eventually (eventually_gt_atTop (D : ℚ)))
  obtain ⟨b, hb⟩ := eventually_atBot.1
    ((q.abs_div_tendsto_atBot_atTop_of_degree_gt r small nz).eventually (eventually_gt_atTop (D : ℚ)))
  obtain ⟨t, k, far, hk⟩ := points (max a (-b))
  let z := (t : ℚ) / L
  have high : (D : ℚ) < |q.eval z / r.eval z| := by
    by_cases right : a ≤ z
    · exact ha z right
    · apply hb
      by_contra! left
      change z > b at left
      change max a (-b) < |z| at far
      exact far.not_ge (abs_le.mpr ⟨by linarith [le_max_right a (-b)],
        (le_of_not_ge right).trans (le_max_left _ _)⟩)
  have rn : r.eval z ≠ 0 := by
    intro e
    rw [e, div_zero, abs_zero] at high
    exact dp'.not_ge high.le
  obtain ⟨u, hu⟩ := clears t
  have rem : (D : ℚ) * r.eval z = q.eval z * ((D*k-u : ℤ) : ℚ) := by
    have ev := congrArg (eval z) (EuclideanDomain.div_add_mod p q)
    simp only [eval_add, eval_mul] at ev
    change q.eval z * (p/q).eval z + r.eval z = p.eval z at ev
    change p.eval z = q.eval z * k at hk
    change (D : ℚ) * (p/q).eval z = u at hu
    rw [Int.cast_sub, Int.cast_mul, ← hu]
    linear_combination (D : ℚ) * (ev + hk)
  have un : D*k-u ≠ 0 := by
    intro e
    rw [e, Int.cast_zero, mul_zero] at rem
    exact mul_ne_zero dp'.ne' rn rem
  have one : (1 : ℚ) ≤ |((D*k-u : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs un
  have eq : q.eval z / r.eval z = (D : ℚ) / ((D*k-u : ℤ) : ℚ) :=
    (div_eq_div_iff rn (by exact_mod_cast un)).mpr rem.symm
  rw [eq, abs_div, abs_of_pos dp'] at high
  exact high.not_ge (div_le_self dp'.le one)

/-- The integer pairs on a rational polynomial parametrization. No
polynomial for the quotient or bound on the degree is part of the data. -/
def curveIntegerPairs (g f : ℚ[X]) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | 1 < p.1 ∧ p.1 < p.2 ∧ p.2 < p.1^3 ∧ p.1^7+1 ∣ p.2^7+1 ∧
      ∃ z : ℚ, g.eval z = p.1 ∧ f.eval z = p.2}

/-- Start directly from infinitely many integer pairs satisfying the
original strict inequalities and the divisibility at each pair. -/
theorem curve_one_pole_integer_pairs {g f : ℚ[X]} (pts : (curveIntegerPairs g f).Infinite) :
    g^7+1 ∣ f^7+1 ∧ f.natDegree ≤ 3*g.natDegree ∧ 10 ≤ g.natDegree := by
  have large (N : ℕ) : ∃ p ∈ curveIntegerPairs g f, N < p.1 := by
    obtain ⟨p, hp, outside⟩ := pts.exists_notMem_finite
      ((Set.finite_Iic N).prod (Set.finite_Iic (N^3)))
    refine ⟨p, hp, lt_of_not_ge fun small => outside ⟨small, ?_⟩⟩
    exact hp.2.2.1.le.trans (Nat.pow_le_pow_left small 3)
  have pos : 0 < g.natDegree := by
    by_contra! flat
    have c := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero flat)
    obtain ⟨N, hn⟩ := exists_nat_gt (g.coeff 0)
    obtain ⟨p, ⟨_, _, _, _, z, hz, _⟩, hp⟩ := large N
    have bigger : g.coeff 0 < (p.1 : ℚ) := hn.trans (by exact_mod_cast hp)
    rw [← hz, c, eval_C, coeff_C_zero] at bigger
    exact lt_irrefl _ bigger
  obtain ⟨L, lp, den⟩ := curve_fixed_denominator pos
  have far (B : ℚ) : ∃ p ∈ curveIntegerPairs g f, ∃ t : ℤ,
      B < |(t : ℚ)/L| ∧ g.eval ((t : ℚ)/L) = p.1 ∧ f.eval ((t : ℚ)/L) = p.2 := by
    obtain ⟨K, hk⟩ := exists_int_gt (B * L)
    let xy (t : ℤ) := (g.eval ((t : ℚ)/L), f.eval ((t : ℚ)/L))
    let embed (p : ℕ × ℕ) : ℚ × ℚ := (p.1, p.2)
    have inj : Function.Injective embed := by
      rintro ⟨a,b⟩ ⟨c,d⟩ eq
      simpa [embed] using eq
    obtain ⟨p, hp, outside⟩ := pts.exists_notMem_finite
      (((Set.finite_Icc (-K) K).image xy).preimage inj.injOn)
    obtain ⟨z, eg, ef⟩ := hp.2.2.2.2
    obtain ⟨t, rfl⟩ := den z (p.1 : ℤ) (by simpa using eg)
    refine ⟨p, hp, t, ?_, eg, ef⟩
    have tall : K < |t| := lt_of_not_ge fun e =>
      outside ⟨t, Set.mem_Icc.mpr (abs_le.mp e), Prod.ext eg ef⟩
    have dl : 0 < (L : ℚ) := by exact_mod_cast lp
    rw [abs_div, abs_of_pos dl, lt_div_iff₀ dl]
    exact hk.trans (by exact_mod_cast tall)
  have dvd : g^7+1 ∣ f^7+1 := by
    have nonzero : g^7+1 ≠ 0 := by
      apply ne_zero_of_natDegree_gt
      rw [← C_1, natDegree_add_C, natDegree_pow]
      positivity
    apply curve_dvd_of_unbounded_quotients lp nonzero
    intro B
    obtain ⟨p, hp, t, big, eg, ef⟩ := far B
    obtain ⟨k, hk⟩ := hp.2.2.2.1
    refine ⟨t, k, big, ?_⟩
    rw [eval_add, eval_pow, eval_one, eval_add, eval_pow, eval_one, eg, ef]
    exact_mod_cast hk
  refine ⟨dvd, ?_⟩
  obtain ⟨h, eq⟩ := dvd
  apply curve_one_pole_unbounded pos eq
  intro B
  obtain ⟨p, hp, t, big, eg, ef⟩ := far B
  refine ⟨(t : ℚ)/L, big, ?_⟩
  rw [eg, ef]
  exact_mod_cast And.intro hp.1 (And.intro hp.2.1 hp.2.2.1)

/-- This includes constant inputs and arbitrary output degree. -/
theorem curve_finite_pairs_through_nine {g f : ℚ[X]} (deg : g.natDegree ≤ 9) :
    (curveIntegerPairs g f).Finite := by
  by_contra inf
  have lower := (curve_one_pole_integer_pairs inf).2.2
  omega

end
end A066023.Parametric
