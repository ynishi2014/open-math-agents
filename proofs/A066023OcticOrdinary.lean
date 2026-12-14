import A066023Denominator

namespace A066023.OcticOrdinary

/-- The highest-weight part of the quartic used to complete the octic square. -/
theorem quartic_leading (x t : ℚ) :
    t^3*(t-x^2) + x^6*(t/8+x^2/64) = (t^2-x^2*t/2-x^4/8)^2 := by ring

/-- A whole prime power in the successor belongs to one of its two factors. -/
theorem prime_power_split {n m p e : ℕ} (hn : 1 < n) (hm : n < m)
    (hd : n^7+1 ∣ m^7+1) (hp : p.Prime) (hpow : p^e ∣ n+1) :
    p^e ∣ shiftedDen n m ∨ p^e ∣ (n+1).gcd (m+1) := by
  have prod : shiftedDen n m * (n+1).gcd (m+1) = n+1 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rw [← prod] at hpow
  by_cases h : p ∣ shiftedDen n m
  · have hg : ¬ p ∣ (n+1).gcd (m+1) := fun hpg =>
      (shiftedDen_prime hp hn hm hd h).1 (hpg.trans (Nat.gcd_dvd_right _ _))
    exact Or.inl (Nat.prime_iff.mp hp |>.pow_dvd_of_dvd_mul_right e hg hpow)
  · exact Or.inr (Nat.prime_iff.mp hp |>.pow_dvd_of_dvd_mul_left e h hpow)

end A066023.OcticOrdinary

#print axioms A066023.OcticOrdinary.quartic_leading
#print axioms A066023.OcticOrdinary.prime_power_split
