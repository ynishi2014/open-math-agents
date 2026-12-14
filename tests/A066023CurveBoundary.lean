import Mathlib

/-!
Independent boundary test for the one-pole argument. In the absence of
integrality the strict inequalities can hold at infinitely many rational
parameters of a bounded interval, even at input degree two.
-/
namespace A066023.CurveBoundary

open Polynomial
noncomputable section

/-- The output may be constant, including the zero dividend H^7 - 1. -/
theorem constant_output :
    let G := (X : ℚ[X])^6
    let H := (1 : ℚ[X])
    G.natDegree = 6 ∧ H.natDegree = 0 ∧ (G^7-1 ∣ H^7-1) := by
  simp

/-- The degree bound is inclusive. The corresponding point on f = g^3
lies on the excluded endpoint for the original sign. -/
theorem cubic_output :
    let G := (X : ℚ[X])^9
    let H := (X : ℚ[X])^27
    G.natDegree = 9 ∧ H.natDegree = 3*G.natDegree ∧ H = G^3 ∧
      H^7-1 = (G^7-1)*(G^14+G^7+1) ∧
      ∀ z : ℚ, ¬ (-H).eval z < ((-G).eval z)^3 := by
  dsimp only
  refine ⟨natDegree_X_pow 9, by rw [natDegree_X_pow, natDegree_X_pow], by ring, by ring, ?_⟩
  intro z
  rw [eval_neg, eval_neg, eval_pow, eval_pow, eval_X]
  exact (show -(z^27) = (-(z^9))^3 by ring).not_lt

def g : ℚ[X] := C 2 - X^2
def f : ℚ[X] := g + (g^7 + 1) * C (1/129)

theorem bounded_rational_parameters :
    (g^7+1 ∣ f^7+1) ∧ g.natDegree = 2 ∧ f.natDegree = 14 ∧
    {z : ℚ | 1 < g.eval z ∧ g.eval z < f.eval z ∧ f.eval z < (g.eval z)^3}.Infinite ∧
    (∀ (n : ℕ) (z : ℚ), g.eval z = n → 1 < n → n = 2) := by
  have dg : g.natDegree = 2 := by
    unfold g
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X_pow]
  refine ⟨?_, dg, ?_, ?_, ?_⟩
  · have h : g^7+1 ∣ f-g := ⟨C (1/129), by unfold f; ring⟩
    have hd := h.trans (sub_dvd_pow_sub_pow f g 7)
    rw [show f^7+1 = f^7-g^7+(g^7+1) by ring]
    exact dvd_add hd (dvd_refl _)
  · have h : (g^7+1).natDegree = 14 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp [natDegree_pow, dg]),
        natDegree_pow, dg]
    have top : ((g^7+1)*C (1/129)).natDegree = 14 := by
      rw [natDegree_mul_C (by norm_num), h]
    unfold f
    exact (natDegree_add_eq_right_of_natDegree_lt (by rw [dg, top]; decide)).trans top
  · refine (Set.Icc_infinite (show (-1/2:ℚ) < 1/2 by norm_num)).mono ?_
    intro z hz
    obtain ⟨lo, hi⟩ := Set.mem_Icc.mp hz
    have a : 7/4 ≤ g.eval z := by
      simp only [g, eval_sub, eval_C, eval_pow, eval_X]
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    have b : g.eval z ≤ 2 := by simp [g, sq_nonneg]
    have pos : 0 < g.eval z := by linarith
    have c := pow_le_pow_left₀ pos.le b 7
    have d := pow_le_pow_left₀ (by norm_num) a 3
    change 1 < g.eval z ∧ g.eval z < f.eval z ∧ f.eval z < (g.eval z)^3
    simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_one]
    exact ⟨by linarith, by linarith [pow_pos pos 7], by linarith⟩
  · intro n z e hn
    have le : (n : ℚ) ≤ 2 := by rw [← e]; simp [g, sq_nonneg]
    have : n ≤ 2 := by exact_mod_cast le
    omega

/-- The lattice can require L > 1. Odd inputs occur at nonintegral
half-integers and the cubic endpoint still has an integral quotient. -/
theorem half_integer_endpoint (j : ℕ) :
    let z := ((2*j+3 : ℕ) : ℚ) / 2
    let p : ℚ[X] := C 2 * X
    p.eval z = ((2*j+3 : ℕ) : ℚ) ∧ (¬ ∃ t : ℤ, z = t) ∧
      (2*j+3)^7+1 ∣ ((2*j+3)^3)^7+1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_mul, eval_C, eval_X]
    ring
  · rintro ⟨t, eq⟩
    have e : ((2*j+3 : ℕ) : ℤ) = t * 2 := by exact_mod_cast (div_eq_iff (by norm_num)).mp eq
    omega
  · let a := (2*j+3)^7
    refine ⟨a^2+1-a, ?_⟩
    rw [show ((2*j+3)^3)^7 = a^3 by unfold a; ring]
    change a^3+1 = (a+1)*(a^2+1-a)
    rw [Nat.mul_sub, show (a+1)*(a^2+1) = (a+1)*a + (a^3+1) by ring,
      Nat.add_sub_cancel_left]

/-- Without the unboundedness condition, the pointwise integer
quotients of 1 by X at 1/(k+1) do not imply polynomial division. -/
theorem reciprocal_parameters :
    ¬ (X : ℚ[X]) ∣ 1 ∧
      ∀ k : ℕ, (1 : ℚ) = (X : ℚ[X]).eval (1 / ((k : ℚ)+1)) * (k+1) := by
  constructor
  · rintro ⟨p, eq⟩
    have e := congrArg (eval 0) eq
    simp at e
  · intro k
    rw [eval_X, div_mul_cancel₀ _ (by positivity)]

end
end A066023.CurveBoundary

#print axioms A066023.CurveBoundary.constant_output
#print axioms A066023.CurveBoundary.cubic_output
#print axioms A066023.CurveBoundary.bounded_rational_parameters
#print axioms A066023.CurveBoundary.half_integer_endpoint
#print axioms A066023.CurveBoundary.reciprocal_parameters
