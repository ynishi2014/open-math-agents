import A066023Branches
import OMAReductions.R_oeis_a066023_R1

/-!
# A global totient obstruction for OEIS A066023

Every hypothetical counterexample forces 343 to divide the totient of n⁷+1.
The existing prime-power case is provided by the project's merged reduction R1.
-/

namespace A066023

def cycloValue (n : ℕ) := (n^7+1)/(n+1)

theorem split_cycloValue (n : ℕ) : (n+1)*cycloValue n=n^7+1 := by
  apply Nat.mul_div_cancel'
  exact_mod_cast (show (n:ℤ)+1 ∣ (n:ℤ)^7+1 from
    ⟨Branches.phi n,by unfold Branches.phi; ring⟩)

theorem cycloValue_cast (n : ℕ) : (cycloValue n : ℤ) = Branches.phi n := by
  apply mul_left_cancel₀ (show (n:ℤ)+1 ≠ 0 by positivity)
  have h : ((n:ℤ)+1)*cycloValue n=(n:ℤ)^7+1 := by exact_mod_cast split_cycloValue n
  rw [h]; unfold Branches.phi; ring

theorem seven_dvd_totient_of_nontrivial_root {d m : ℕ} (hd : 0<d) (hpow : d ∣ m^7+1)
    (hnon : ¬ d ∣ m+1) : 7 ∣ d.totient := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let x := -(m : ZMod d)
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hpow
  push_cast at h
  have hx : x^7=1 := by dsimp [x]; linear_combination -h
  let u : (ZMod d)ˣ := ⟨x,x^6,by convert hx using 1;ring,by convert hx using 1;ring⟩
  have hu : u^7=1 := Units.ext (by simpa [u] using hx)
  have hne : u≠1 := by
    intro h1; apply hnon; apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hval := congrArg Units.val h1
    change -(m : ZMod d) = 1 at hval
    push_cast
    linear_combination -hval
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← ZMod.card_units_eq_totient, ←orderOf_eq_prime hu hne]
  exact orderOf_dvd_card

theorem cyclo_shared_prime {p n : ℕ} (hp : p.Prime) (hc : p ∣ cycloValue n)
    (hl : p ∣ n+1) : p=7 := by
  have hd : (p:ℤ) ∣ Branches.phi n := by rw [←cycloValue_cast]; exact_mod_cast hc
  have hlin : (p:ℤ) ∣ (n:ℤ)+1 := by exact_mod_cast hl
  have h7 : (p:ℤ) ∣ 7 := by
    let x : ℤ := n
    rw [show (7:ℤ)=Branches.phi x-(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) by
      unfold Branches.phi; ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left hlin _)
  exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h7)

private theorem factor_growth (n : ℕ) (S : Finset ℕ) (hS : S ⊆ (cycloValue n).primeFactors) :
    7^S.card * (n+1).totient ∣ ((∏ p ∈ S,p)*(n+1)).totient := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hnot ih =>
    have hmem := hS (Finset.mem_insert_self p S)
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hc := Nat.dvd_of_mem_primeFactors hmem
    have hrest := ih (fun i hi => hS (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem hnot, pow_succ, Finset.prod_insert hnot, Nat.mul_assoc p]
    by_cases hl : p ∣ n+1
    · have h7 := cyclo_shared_prime hp hc hl
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hl _)]
      simpa only [h7, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_dvd_mul_left 7 hrest
    · have hpn : p ∣ n^7+1 := by rw [←split_cycloValue]; exact dvd_mul_of_dvd_right hc _
      have hseven := seven_dvd_totient_of_nontrivial_root hp.pos hpn hl
      rw [Nat.totient_prime hp] at hseven
      have hno : ¬p ∣ (∏ a ∈ S,a)*(n+1) := by
        intro h; rcases hp.dvd_mul.mp h with h | h
        · obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
          have hqp := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_of_mem hq))
          exact hnot (((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm ▸ hq)
        · exact hl h
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hno]
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using mul_dvd_mul hseven hrest

/-- Each distinct prime of Φ₁₄(n) contributes another factor of seven beyond φ(n+1). -/
theorem cyclo_totient_growth (n : ℕ) :
    7^(cycloValue n).primeFactors.card * (n+1).totient ∣ (n^7+1).totient := by
  apply (factor_growth n _ (Finset.Subset.refl _)).trans
  apply Nat.totient_dvd_of_dvd
  rw [←split_cycloValue, mul_comm (n+1)]
  exact mul_dvd_mul (Nat.prod_primeFactors_dvd _) (dvd_refl _)

theorem one_lt_cycloValue {n : ℕ} (hn : 1<n) : 1 < cycloValue n := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  have e : (n:ℤ)=(a:ℤ)+2 := by rw [ha];push_cast;ring
  have h : (1:ℤ) < cycloValue n := by
    rw [cycloValue_cast,e];unfold Branches.phi;apply sub_pos.mp;ring_nf;positivity
  exact_mod_cast h

lemma small_factorization {c : ℕ} (hc : 1<c) (h : c.primeFactors.card ≤ 2) :
    (∃ p a : ℕ, p.Prime ∧ c=p^a) ∨
      (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ c=p^a*q^b) := by
  have prod := Nat.prod_primeFactors_pow_factorization (show c≠0 by omega)
  have hpos : 0<c.primeFactors.card := by
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd (show c≠1 by omega)
    exact Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpc,by omega⟩⟩
  by_cases h1 : c.primeFactors.card=1
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h1
    left; refine ⟨p,c.factorization p,Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self _),?_⟩
    simpa only [hp, Finset.prod_singleton] using prod
  · obtain ⟨p,q,hpq,hpq'⟩ := Finset.card_eq_two.mp (show c.primeFactors.card=2 by omega)
    right; refine ⟨p,q,c.factorization p,c.factorization q,?_,?_,?_⟩
    · apply Nat.prime_of_mem_primeFactors; rw [hpq']; simp
    · apply Nat.prime_of_mem_primeFactors; rw [hpq']; simp
    · simpa [hpq',hpq] using prod

/-- Any admissible m inside (n,n³) forces 7³ | totient(n⁷+1). -/
theorem totient_343_obstruction {n m : ℕ} (hn : 1<n) (hl : n < m) (hr : m < n^3)
    (hd : n^7+1 ∣ m^7+1) : 343 ∣ (n^7+1).totient := by
  let c := cycloValue n
  have hc : 1<c := one_lt_cycloValue hn
  have enough := cyclo_totient_growth n
  have no_one (p a : ℕ) (hp : p.Prime) (h : c=p^a) : False := by
    have hi : Branches.phi n = (p:ℤ)^a := by rw [←cycloValue_cast];exact_mod_cast h
    have solved := OMA.R_oeis_a066023_R1.cube_of_cycl_prime_power hn hp hi
    have hm : OMA.S_oeis_a066023.a n ≤ m := by
      apply Nat.sInf_le
      obtain ⟨k,hk⟩ := hd
      refine ⟨k,?_,by simpa [Nat.mul_comm] using hk⟩
      by_contra! hkey
      have hmul := Nat.mul_le_mul_left (n^7+1) hkey
      have hlt := Nat.pow_lt_pow_left hl (by decide : 7≠0)
      omega
    omega
  by_cases hlin : n+1 ∣ m+1
  · have h3 : 3 ≤ c.primeFactors.card := by
      by_contra! hsmall
      rcases small_factorization hc (by omega) with ⟨p,a,hp,h⟩ | ⟨p,q,a,b,hp,hq,h⟩
      · exact no_one p a hp h
      · obtain ⟨t,ht⟩ := hlin
        have hfac : Branches.phi n=(p:ℤ)^a*(q:ℤ)^b := by rw [←cycloValue_cast]; exact_mod_cast h
        exact Branches.no_two_prime_powers hn hl hr (by simpa [Nat.mul_comm] using ht) hp hq hfac hd
    apply dvd_trans _ enough
    exact dvd_mul_of_dvd_left (show 7^3 ∣ 7^c.primeFactors.card from pow_dvd_pow _ h3) _
  · have h2 : 2 ≤ c.primeFactors.card := by
      by_contra! hsmall
      have prod := Nat.prod_primeFactors_pow_factorization (show c≠0 by omega)
      by_cases hz : c.primeFactors.card=0
      · rw [Finset.card_eq_zero.mp hz,Finset.prod_empty] at prod;omega
      obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show c.primeFactors.card=1 by omega)
      have prime : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self _)
      exact no_one p _ prime (by simpa only [hp,Finset.prod_singleton] using prod)
    have hh : n+1 ∣ n^7+1 := ⟨cycloValue n,(split_cycloValue n).symm⟩
    have h7 := seven_dvd_totient_of_nontrivial_root (Nat.succ_pos n) (hh.trans hd) hlin
    exact (mul_dvd_mul (show 7^2 ∣ 7^c.primeFactors.card from pow_dvd_pow _ h2) h7).trans enough

end A066023
