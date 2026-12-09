import A066023SevenContext
import A066023TwoPrimeReduction

namespace A066023.Kronecker
open OMA.S_oeis_a066023 OMA.R_oeis_a066023_R1

theorem seven_linear_root {x : ℕ} (h : 7 ∣ x^7+1) : 7 ∣ x+1 := by
  have hmod := (ZMod.natCast_eq_zero_iff (x^7+1) 7).mpr h
  push_cast at hmod
  apply (ZMod.natCast_eq_zero_iff (x+1) 7).mp
  simpa only [Nat.cast_add,Nat.cast_one] using (by decide : ∀ z : ZMod 7,z^7+1=0 → z+1=0) x hmod

theorem SevenCandidate.not_low {i j : Fin 4} (hij : i<j) (w : SevenCandidate i.val j.val) : False := by
  have ev (q : Fin 4) : LowPairs.r (w.n:ℤ) q = -(-(w.n:ℤ))^q.val := by
    fin_cases q <;> simp [LowPairs.r] <;> ring
  apply LowPairs.no_pair (by have := w.large;omega) w.lower w.upper i j hij
  rw [w.factor,ev,ev]
  have hn : (7:ℤ) ∣ (w.n:ℤ)+1 := by exact_mod_cast w.linN
  have hm : (7:ℤ) ∣ (w.m:ℤ)+1 := by exact_mod_cast w.linM
  have Hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  have Hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
  push_cast at Hn Hm
  have hd : (7:ℤ) ∣ (w.m:ℤ)-(-(-(w.n:ℤ))^i.val) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [show -(w.n:ZMod 7)=1 by linear_combination -Hn,one_pow]
    linear_combination Hm
  have cop : IsCoprime (7:ℤ) (w.u:ℤ) := by
    have co : IsCoprime ((7:ℤ)*((w.n:ℤ)+1)) ((w.u:ℤ)*w.v) := by simpa using w.disjoint.isCoprime
    exact co.of_mul_left_left.of_mul_right_left
  rw [←mul_assoc]
  exact mul_dvd_mul (cop.mul_dvd hd w.leftRoot) w.rightRoot

private theorem seven_cover_equal {i : Fin 7} (w : SevenCandidate i.val i.val) (j : Fin 7) :
    Nonempty (SevenCandidate i.val j.val) := by
  refine ⟨{w with u:=w.u*w.v,v:=1,factor:=?_,coprime:=by simp,disjoint:=?_,leftRoot:=?_,rightRoot:=by simp}⟩
  · simpa [Nat.cast_mul] using w.factor
  · simpa using w.disjoint
  · rw [Nat.cast_mul]
    exact w.coprime.isCoprime.mul_dvd w.leftRoot w.rightRoot

theorem cube_of_seven_pair_cover
    (base : ∀ {n : ℕ},1<n → (cycloValue n).primeFactors.card≤2 → a n=n^3)
    (pairs : ∀ i j : Fin 7, i<j → SevenCandidate i.val j.val → False) {n : ℕ} (hn : 1 < n)
    (count : ((cycloValue n).primeFactors.erase 7).card ≤ 2) : a n=n^3 := by
  by_cases hN : n≤5000
  · exact cube_through_5000 hn hN
  have big : 5000≤n := by omega
  by_cases h7 : 7∣cycloValue n
  · obtain ⟨c,he⟩ := h7
    have eq : Branches.phi n=7*(c:ℤ) := by rw [←cycloValue_cast,he];push_cast;rfl
    have hbig : 1<c := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le big
      have hx : (n:ℤ)=(s:ℤ)+5000 := by rw [hs];push_cast;ring
      have hb : (7:ℤ)<Branches.phi n := by rw [hx];unfold Branches.phi;apply sub_pos.mp;ring_nf;positivity
      rw [eq] at hb;omega
    have h7c : ¬7 ∣ c := by
      rintro ⟨z,hz⟩
      apply Branches.seven_square_free n
      rw [eq,hz];push_cast;exact ⟨z,by ring⟩
    have hc : c ∣ cycloValue n := by rw [he];exact dvd_mul_left ..
    have count' : c.primeFactors.card≤2 := by
      refine le_trans (Finset.card_le_card ?_) count
      intro r hr
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
      exact Finset.mem_erase.mpr ⟨by rintro rfl;exact h7c hd,Nat.mem_primeFactors.mpr ⟨hp,hd.trans hc,by have := one_lt_cycloValue hn;omega⟩⟩
    rcases small_factorization hbig count' with ⟨p,A,hp,h⟩|⟨p,q,A,B,hp,hq,h⟩
    · apply large_seven_cofactor big hp (e:=A)
      rw [eq,h,Nat.cast_pow]
    by_cases hpq : p=q
    · subst q;rw [←pow_add] at h
      apply large_seven_cofactor big hp (e:=A+B)
      rw [eq,h,Nat.cast_pow]
    have co : (7*(n+1)).Coprime c := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra! hg
      obtain ⟨r,pr,hd⟩ := Nat.exists_prime_and_dvd hg
      have hrc := hd.trans (Nat.gcd_dvd_right ..)
      rcases pr.dvd_mul.mp (hd.trans (Nat.gcd_dvd_left ..)) with hdiv|hdiv
      · exact h7c (((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp hdiv) ▸ hrc)
      · exact h7c ((cyclo_shared_prime pr (hrc.trans hc) hdiv) ▸ hrc)
    apply cube_of_gap hn
    intro m lo hi hd
    have lin : 7*(n+1) ∣ n^7+1 := by
      rw [←split_cycloValue,he];exact ⟨c,by ring⟩
    have lin7 : 7 ∣ n^7+1 := (dvd_mul_right ..).trans lin
    have fact : Branches.phi n=7*((p:ℤ)^A*(q:ℤ)^B) := by rw [eq,h];push_cast;rfl
    have div : Branches.phi n ∣ (m:ℤ)^7+1 := by
      rw [←cycloValue_cast];exact_mod_cast (show cycloValue n∣n^7+1 by rw [←split_cycloValue];exact dvd_mul_left ..).trans hd
    have uvd : (p:ℤ)^A*(q:ℤ)^B∣Branches.phi n := by rw [fact];exact dvd_mul_left ..
    have ud : (p:ℤ)^A∣Branches.phi n := (dvd_mul_right ..).trans uvd
    have vd : (q:ℤ)^B∣Branches.phi n := (dvd_mul_left ..).trans uvd
    obtain ⟨i,hi'⟩ := Branches.raw_prime_power_branch hp ud (ud.trans div)
    obtain ⟨j,hj⟩ := Branches.raw_prime_power_branch hq vd (vd.trans div)
    let w : SevenCandidate i.val j.val := {
      n:=n,m:=m,u:=p^A,v:=q^B,large:=big,lower:=lo,upper:=hi
      linN:=seven_linear_root lin7,linM:=seven_linear_root (lin7.trans hd),linear:=lin.trans hd
      factor:=by simpa using fact
      coprime:=((Nat.coprime_primes hp hq).mpr hpq).pow A B
      disjoint:=h ▸ co
      leftRoot:=by simpa [Branches.rawRoot] using hi'
      rightRoot:=by simpa [Branches.rawRoot] using hj }
    rcases lt_trichotomy i j with H|H|H
    · exact pairs i j H w
    · subst j
      by_cases hz : i=0
      · subst i;exact (seven_cover_equal w 1).elim (pairs 0 1 (by decide))
      · exact (seven_cover_equal w 0).elim (fun v => pairs 0 i (by omega) v.symm)
    · exact pairs j i H w.symm
  · have nh : 7∉(cycloValue n).primeFactors := fun hh => h7 (Nat.mem_primeFactors.mp hh).2.1
    rw [Finset.erase_eq_of_notMem nh] at count
    exact base hn count
end A066023.Kronecker
