import A066023Totient
namespace A066023
/-- Group the full primary divisors of c according to which of two integer differences they divide. -/
theorem partition_primary_divisors {c : ℕ} {a b : ℤ} (hc : c≠0)
    (cover : ∀ p∈c.primeFactors, (p:ℤ)^c.factorization p∣a ∨ (p:ℤ)^c.factorization p∣b) :
    ∃ u v : ℕ,c=u*v ∧ u.Coprime v ∧ (u:ℤ)∣a ∧ (v:ℤ)∣b := by
  classical
  have part (S : Finset ℕ) (hS : S⊆c.primeFactors) :
      ∃ u v : ℕ,(∏ p ∈ S,p^c.factorization p)=u*v ∧ u.Coprime v ∧ (u:ℤ)∣a ∧ (v:ℤ)∣b := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,1,by simp,by simp,by simp,by simp⟩
    | @insert p S np ih =>
      have hsub : S⊆c.primeFactors := fun q hq => hS (Finset.mem_insert_of_mem hq)
      have mp := hS (Finset.mem_insert_self p S)
      have prime := Nat.prime_of_mem_primeFactors mp
      obtain ⟨u,v,fac,uv,ua,vb⟩ := ih hsub
      have cp : p.Coprime (∏ q ∈ S,q^c.factorization q) := by
        apply prime.coprime_iff_not_dvd.mpr
        intro bad
        obtain ⟨q,hq,hpq⟩ := (prime.prime.dvd_finsetProd_iff _).mp bad
        have eqq := (Nat.prime_dvd_prime_iff_eq prime (Nat.prime_of_mem_primeFactors (hsub hq))).mp
          (prime.dvd_of_dvd_pow hpq)
        exact np (eqq ▸ hq)
      rw [fac] at cp
      have pu := (Nat.coprime_mul_iff_right.mp cp).1.pow_left (c.factorization p)
      have pv := (Nat.coprime_mul_iff_right.mp cp).2.pow_left (c.factorization p)
      rw [Finset.prod_insert np,fac]
      rcases cover p mp with pa|pb
      · exact ⟨p^c.factorization p*u,v,by ring,pv.mul_left uv,by
          rw [Nat.cast_mul,Nat.cast_pow];exact pu.isCoprime.mul_dvd pa ua,vb⟩
      · exact ⟨u,p^c.factorization p*v,by ring,pu.symm.mul_right uv,ua,by
          rw [Nat.cast_mul,Nat.cast_pow];exact pv.isCoprime.mul_dvd pb vb⟩
  obtain ⟨u,v,fac,uv,h₁,h₂⟩ := part c.primeFactors (Finset.Subset.refl _)
  exact ⟨u,v,(Nat.prod_primeFactors_pow_factorization hc).trans fac,uv,h₁,h₂⟩
end A066023
