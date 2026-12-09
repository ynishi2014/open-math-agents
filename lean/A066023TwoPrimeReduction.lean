import A066023PairContext
import A066023FiniteRange
import OMAReductions.R_oeis_a066023_R1

namespace A066023.Kronecker
open OMA.S_oeis_a066023 OMA.R_oeis_a066023_R1

theorem large_seven_cofactor {n p e : ℕ} (hn : 5000 ≤ n) (hp : p.Prime)
    (he : Branches.phi n=7*(p:ℤ)^e) : a n=n^3 := by
  apply cube_of_large_prime_power (p:=p) (e:=e) (by omega) hp (by change (p:ℤ)^e ∣ Branches.phi n;rw [he];exact dvd_mul_left _ _)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hn
  have hx : (n:ℤ)=(s:ℤ)+5000 := by rw [hs];push_cast;ring
  have hh : 14*(n:ℤ)^4 ≤ Branches.phi n := by
    rw [hx];unfold Branches.phi;apply sub_nonneg.mp;ring_nf;positivity
  rw [he] at hh
  linarith

private theorem has_seven {n p q A B : ℕ} (hn : 5000≤n) (hp : p.Prime) (hq : q.Prime)
    (he : cycloValue n=p^A*q^B) (h7 : 7∣cycloValue n) : a n=n^3 := by
  rw [he] at h7
  have hf : Branches.phi n=(p:ℤ)^A*(q:ℤ)^B := by rw [←cycloValue_cast,he];push_cast;rfl
  have pick {r s d k : ℕ} (hr : r.Prime) (hs : s.Prime) (h : 7 ∣ r^d)
      (hf : Branches.phi n=(r:ℤ)^d*(s:ℤ)^k) : a n=n^3 := by
    have hr7 : 7=r := (Nat.prime_dvd_prime_iff_eq (by decide) hr).mp (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 7) h)
    subst r
    have hnz : d≠0 := by rintro rfl;norm_num at h
    have hd : d=1 := by
      by_contra! hh
      apply Branches.seven_square_free n
      rw [hf]
      exact dvd_mul_of_dvd_left (show (7:ℤ)^2 ∣ 7^d from pow_dvd_pow _ (by omega)) _
    apply large_seven_cofactor hn hs (e:=k)
    simpa [hd] using hf
  rcases (show Nat.Prime 7 by decide).dvd_mul.mp h7 with h|h
  · exact pick hp hq h hf
  · exact pick hq hp h (hf.trans (mul_comm ..))

private theorem cover_equal {i : Fin 7} (w : Candidate i.val i.val) (j : Fin 7) : Nonempty (Candidate i.val j.val) := by
  refine ⟨{w with u:=w.u*w.v,v:=1,factor:=?_,coprime:=by simp,disjoint:=?_,leftRoot:=?_,rightRoot:=by simp}⟩
  · simpa [Nat.cast_mul] using w.factor
  · simpa using w.disjoint
  · rw [Nat.cast_mul]
    exact w.coprime.isCoprime.mul_dvd w.leftRoot w.rightRoot

theorem cube_of_pair_cover
    (pairs : ∀ i j : Fin 7, i<j → Candidate i.val j.val → False) {n : ℕ} (hn : 1 < n)
    (count : (cycloValue n).primeFactors.card ≤ 2) : a n=n^3 := by
  by_cases hN : n≤5000
  · exact cube_through_5000 hn hN
  have big : 5000≤n := by omega
  rcases small_factorization (one_lt_cycloValue hn) count with ⟨p,A,hp,he⟩|⟨p,q,A,B,hp,hq,he⟩
  · apply cube_of_cycl_prime_power (p:=p) (e:=A) hn hp
    change Branches.phi n=_
    rw [←cycloValue_cast,he,Nat.cast_pow]
  by_cases hpq : p=q
  · subst q
    rw [←pow_add] at he
    apply cube_of_cycl_prime_power (p:=p) (e:=A+B) hn hp
    change Branches.phi n=_
    rw [←cycloValue_cast,he,Nat.cast_pow]
  by_cases h7 : 7∣cycloValue n
  · exact has_seven big hp hq he h7
  have co : (n+1).Coprime (cycloValue n) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra! hg
    obtain ⟨r,hp,hd⟩ := Nat.exists_prime_and_dvd hg
    have hrc := hd.trans (Nat.gcd_dvd_right ..)
    have hr := cyclo_shared_prime hp hrc (hd.trans (Nat.gcd_dvd_left ..))
    exact h7 (hr ▸ hrc)
  apply cube_of_gap hn
  intro m hl hr hv
  have eq : Branches.phi n=(p:ℤ)^A*(q:ℤ)^B := by rw [←cycloValue_cast,he];push_cast;rfl
  have hpw : (p:ℤ)^A∣Branches.phi n := eq ▸ dvd_mul_right _ _
  have hqw : (q:ℤ)^B∣Branches.phi n := eq ▸ dvd_mul_left _ _
  have hdiv : Branches.phi n ∣ (m:ℤ)^7+1 := by
    rw [←cycloValue_cast]
    exact_mod_cast (show cycloValue n ∣ n^7+1 by rw [←split_cycloValue];exact dvd_mul_left ..).trans hv
  obtain ⟨i,hi⟩ := Branches.raw_prime_power_branch hp hpw (hpw.trans hdiv)
  obtain ⟨j,hj⟩ := Branches.raw_prime_power_branch hq hqw (hqw.trans hdiv)
  let w : Candidate i.val j.val := {
    n:=n,m:=m,u:=p^A,v:=q^B,large:=big,lower:=hl,upper:=hr
    linear:=(show n+1 ∣ n^7+1 by rw [←split_cycloValue];exact dvd_mul_right ..).trans hv
    factor:=by simpa using eq
    coprime:=((Nat.coprime_primes hp hq).mpr hpq).pow A B
    disjoint:=he ▸ co
    leftRoot:=by simpa [Branches.rawRoot] using hi
    rightRoot:=by simpa [Branches.rawRoot] using hj }
  rcases lt_trichotomy i j with h|h|h
  · exact pairs i j h w
  · subst j
    by_cases hz : i=0
    · subst i
      exact (cover_equal w 1).elim (pairs 0 1 (by decide))
    · exact (cover_equal w 0).elim (fun v => pairs 0 i (by omega) v.symm)
  · exact pairs j i h w.symm

end A066023.Kronecker
