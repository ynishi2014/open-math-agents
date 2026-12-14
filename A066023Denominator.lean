import A066023Totient

/-!
# Prime factors of the reduced denominator

For any solution write (m+1)/(n+1) in lowest terms. Its denominator is a
unitary divisor of n+1. Every prime dividing it is 1 modulo 7.
-/

namespace A066023

def shiftedDen (n m : ℕ) := (n+1)/((n+1).gcd (m+1))

private theorem seventh_valuation (x : ℕ) (h : 7∣x+1) :
    (x^7+1).factorization 7=(x+1).factorization 7+padicValNat 7 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hx : ¬ 7∣x := by omega
  simpa [Nat.factorization_def _ (by decide : Nat.Prime 7)] using
    (padicValNat.pow_add_pow (p:=7) (x:=x) (y:=1) (n:=7) (by decide) h hx (by decide))

private theorem shifted_valuation {p n m : ℕ} (hp : p.Prime) (hn : 1 < n) (hm : n < m)
    (hd : n^7+1 ∣ m^7+1) (hpn : p∣n+1) (hpm : p∣m+1) :
    (n+1).factorization p ≤ (m+1).factorization p := by
  by_cases h7 : p=7
  · subst p
    have h := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd 7
    rw [seventh_valuation _ hpn,seventh_valuation _ hpm] at h
    omega
  · have hnc : n+1∣n^7+1 := ⟨cycloValue n,(split_cycloValue n).symm⟩
    have h := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr (hnc.trans hd) p
    rw [←split_cycloValue m,Nat.factorization_mul (by omega)
      (ne_of_gt ((one_lt_cycloValue (hn.trans hm)).trans' Nat.zero_lt_one)),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun hc => h7 (cyclo_shared_prime hp hc hpm)),add_zero] at h
    exact h

theorem shiftedDen_dvd (n m : ℕ) : shiftedDen n m ∣ n+1 :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- A prime missing from the common factor is wholly absent from m+1 and is 1 modulo 7. -/
theorem shiftedDen_prime {p n m : ℕ} (hp : p.Prime) (hn : 1 < n) (hm : n < m)
    (hd : n^7+1 ∣ m^7+1) (hu : p∣shiftedDen n m) : (¬p∣m+1) ∧ 7∣p-1 := by
  have hpn := hu.trans (shiftedDen_dvd n m)
  have gpos := Nat.gcd_pos_of_pos_left (m+1) (Nat.succ_pos n)
  have upos : 0<shiftedDen n m := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_left _ _)) gpos
  have hpm : ¬p∣m+1 := by
    intro hc
    have le := shifted_valuation hp hn hm hd hpn hc
    have hpos := (Nat.mem_primeFactors.mpr ⟨hp,hu,upos.ne'⟩)
    have h0 : (shiftedDen n m).factorization p=0 := by
      rw [shiftedDen,Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd (by omega) (by omega),Finsupp.inf_apply,inf_eq_left.mpr le,Nat.sub_self]
    exact (Finsupp.mem_support_iff.mp hpos) h0
  refine ⟨hpm,?_⟩
  have hN : n+1∣n^7+1 := ⟨cycloValue n,(split_cycloValue n).symm⟩
  simpa [Nat.totient_prime hp] using seven_dvd_totient_of_nontrivial_root hp.pos (hpn.trans (hN.trans hd)) hpm

/-- A reduced denominator u of a shifted ratio is coprime to (n+1)/u. -/
theorem shiftedDen_unitary {n m : ℕ} (hn : 1 < n) (hm : n < m) (hd : n^7+1∣m^7+1) :
    (shiftedDen n m).Coprime ((n+1).gcd (m+1)) := by
  apply Nat.coprime_of_dvd
  intro p hp hu hg
  exact (shiftedDen_prime hp hn hm hd hu).1 (hg.trans (Nat.gcd_dvd_right _ _))

/-- Each distinct prime of the denominator contributes an additional factor of seven. -/
theorem denominator_totient_growth {n m : ℕ} (hn : 1 < n) (hm : n < m) (hd : n^7+1∣m^7+1) :
    7^((cycloValue n).primeFactors.card+(shiftedDen n m).primeFactors.card) ∣ (n^7+1).totient := by
  let u := shiftedDen n m
  have hu : u≠0 := by
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left (m+1) (Nat.succ_pos n))).ne'
  have hpow : 7^u.primeFactors.card ∣ u.totient := by
    rw [Nat.totient_eq_prod_factorization hu,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact dvd_mul_of_dvd_right
      ((shiftedDen_prime (Nat.prime_of_mem_primeFactors hp) hn hm hd (Nat.dvd_of_mem_primeFactors hp)).2) _
  rw [pow_add]
  exact (mul_dvd_mul (dvd_refl _) (hpow.trans (Nat.totient_dvd_of_dvd (shiftedDen_dvd n m)))).trans
    (cyclo_totient_growth n)

end A066023
