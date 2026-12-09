import A066023SevenReduction
import A066023Partition
namespace A066023.Kronecker

private theorem cofactor_coprime {n c : ℕ} (d : c∣cycloValue n) (no : ¬7∣c) :
    (7*(n+1)).Coprime c := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra! h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  have pc := pd.trans (Nat.gcd_dvd_right ..)
  rcases hp.dvd_mul.mp (pd.trans (Nat.gcd_dvd_left ..)) with p7|pn
  · exact no (((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp p7) ▸ pc)
  · exact no ((cyclo_shared_prime hp (pc.trans d) pn) ▸ pc)

theorem needs_third_of_pair_covers
    (pairs : ∀ i j : Fin 7,i<j → Candidate i.val j.val → False)
    (seven : ∀ i j : Fin 7,i<j → SevenCandidate i.val j.val → False)
    {n m : ℕ} (hn : 1 < n) (lo : n < m) (hi : m < n^3) (hd : n^7+1∣m^7+1)
    (i j : Fin 7) (hij : i<j) :
    ∃ p∈(cycloValue n).primeFactors, p≠7 ∧
      ¬(p:ℤ)^(cycloValue n).factorization p∣(m:ℤ)-Branches.rawRoot n i ∧
      ¬(p:ℤ)^(cycloValue n).factorization p∣(m:ℤ)-Branches.rawRoot n j := by
  by_cases sm : n≤5000
  · exact (gap_through_5000 hn sm lo hi hd).elim
  have large : 5000≤n := by omega
  have hf := (one_lt_cycloValue hn).trans' Nat.zero_lt_one
  by_contra h
  have choices {c : ℕ} (hc : c≠0) (d : c∣cycloValue n) (no : ¬7∣c) :
      ∃ u v : ℕ,c=u*v ∧ u.Coprime v ∧
        (u:ℤ)∣(m:ℤ)-Branches.rawRoot n i ∧ (v:ℤ)∣(m:ℤ)-Branches.rawRoot n j := by
    apply partition_primary_divisors hc
    intro p pc
    have pr := Nat.prime_of_mem_primeFactors pc
    have pd := Nat.dvd_of_mem_primeFactors pc
    have fm := Nat.mem_primeFactors.mpr ⟨pr,pd.trans d,hf.ne'⟩
    have pp : p≠7 := by rintro rfl;exact no pd
    have le := (Nat.factorization_le_iff_dvd hc hf.ne').mpr d p
    have sub : (p:ℤ)^c.factorization p∣(p:ℤ)^(cycloValue n).factorization p := pow_dvd_pow _ le
    by_cases a : (p:ℤ)^(cycloValue n).factorization p∣(m:ℤ)-Branches.rawRoot n i
    · exact Or.inl (sub.trans a)
    right;apply sub.trans
    by_contra b
    exact h ⟨p,fm,pp,a,b⟩
  by_cases h7 : 7∣cycloValue n
  · obtain ⟨c,eq⟩ := h7
    have nz : c≠0 := by rintro rfl;omega
    have co : ¬7∣c := by
      rintro ⟨z,hz⟩
      apply Branches.seven_square_free n
      rw [←cycloValue_cast,eq,hz];push_cast;exact ⟨z,by ring⟩
    have cd : c∣cycloValue n := eq ▸ dvd_mul_left ..
    obtain ⟨u,v,prod,uv,ua,vb⟩ := choices nz cd co
    have lin : 7*(n+1)∣n^7+1 := by rw [←split_cycloValue,eq];exact ⟨c,by ring⟩
    have s7 := (show 7∣7*(n+1) from dvd_mul_right ..).trans lin
    apply seven i j hij {
      n:=n,m:=m,u:=u,v:=v,large:=large,lower:=lo,upper:=hi,
      linN:=seven_linear_root s7,linM:=seven_linear_root (s7.trans hd),linear:=lin.trans hd,
      factor:=by rw [←cycloValue_cast,eq,prod];push_cast;rfl,
      coprime:=uv,disjoint:=prod ▸ cofactor_coprime cd co,
      leftRoot:=by simpa only [Branches.rawRoot] using ua,
      rightRoot:=by simpa only [Branches.rawRoot] using vb}
  · obtain ⟨u,v,prod,uv,ua,vb⟩ := choices hf.ne' (dvd_refl _) h7
    have cop := cofactor_coprime (dvd_refl (cycloValue n)) h7
    have c0 : (n+1).Coprime (cycloValue n) := (Nat.coprime_mul_iff_left.mp cop).2
    apply pairs i j hij {
      n:=n,m:=m,u:=u,v:=v,large:=large,lower:=lo,upper:=hi,
      linear:=(show n+1∣n^7+1 from ⟨cycloValue n,(split_cycloValue n).symm⟩).trans hd,
      factor:=by rw [←cycloValue_cast,prod,Nat.cast_mul],
      coprime:=uv,disjoint:=prod ▸ c0,
      leftRoot:=by simpa only [Branches.rawRoot] using ua,
      rightRoot:=by simpa only [Branches.rawRoot] using vb}

end A066023.Kronecker
