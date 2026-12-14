import Mathlib

namespace A066023.QuarticSuccessorPowers

/-- The quartic after clearing its fixed denominator. -/
def equation {R : Type*} [CommRing R] (x a t : R) : R :=
  64*t*(t-1)*(t-1-x)*(t-1-x-x^2) +
    (1+x+x^2+x^3+x^4+x^5+x^6)*(8*t+x^2+64*a)

theorem frobenius_equation {R : Type*} [CommRing R] (p h : ℕ)
    [Fact p.Prime] [CharP R p] (b a t : R) :
    equation (1-b^(h*p)) (a^p) (t^p) = (equation (1-b^h) a t)^p := by
  rw [pow_mul]
  change equation (1-frobenius R p (b^h)) (frobenius R p a) (frobenius R p t) =
    frobenius R p (equation (1-b^h) a t)
  have h₈ : frobenius R p (8 : R) = 8 := map_natCast (frobenius R p) 8
  have h₆₄ : frobenius R p (64 : R) = 64 := map_natCast (frobenius R p) 64
  simp [equation, h₈, h₆₄]

/-- Even after the ramification losses and two pole directions, the marked
zeros exceed the total pole order of the scaled ordinate. -/
theorem marked_zero_excess (h e q : ℤ) (hh : 1 ≤ h) (he : 0 < e) (hq : 0 < q) :
    2*(q*h)*e < (6*h*e-2*e)*q := by
  have pos := mul_pos (mul_pos (show 0 < 4*h-2 by omega) he) hq
  linarith only [pos]

theorem differential_zero_excess (k e : ℤ) (hk : 0 < k) (he : 0 < e) :
    2*k*e+e-2 < 6*k*e := by
  have pos := mul_pos (show 0 < 4*k-1 by omega) he
  linarith only [pos]

/-- The involution on nonzero centers pairs equal outputs if the quadratic
coefficient of the local label polynomial is nonzero. -/
theorem paired_outputs {F : Type*} [Field F] (v w s : F) (hw : w ≠ 0) (hs : s ≠ 0) :
    s+v+w/s = w/s+v+w/(w/s) := by
  field_simp
  ring

end A066023.QuarticSuccessorPowers

#print axioms A066023.QuarticSuccessorPowers.frobenius_equation
#print axioms A066023.QuarticSuccessorPowers.marked_zero_excess
#print axioms A066023.QuarticSuccessorPowers.differential_zero_excess
#print axioms A066023.QuarticSuccessorPowers.paired_outputs
