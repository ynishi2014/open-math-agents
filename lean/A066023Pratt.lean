import A066023Finite

namespace A066023.Pratt

/-- Residues of the successive half exponents, supplied as numerals so the
kernel checks each modular multiplication independently. -/
def trace (p a : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], e, v => decide (e=0 ∧ v=1)
  | w::ws, e, v => decide (v=(w*w*(if e%2=0 then 1 else a))%p) && trace p a ws (e/2) w

private theorem trace_sound (p a : ℕ) (ws : List ℕ) (e v : ℕ) (ok : trace p a ws e v=true) :
    (v:ZMod p)=(a:ZMod p)^e := by
  induction ws generalizing e v with
  | nil => obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok; simp
  | cons w ws ih =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := ih (e/2) w ok.2
    rw [ok.1,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,h,←pow_add]
    split
    next he => rw [Nat.cast_one,mul_one]; congr 1; omega
    next he => rw [←pow_succ]; congr 1; omega

structure Test where
  residue : ℕ
  halves : List ℕ

structure Factor where
  prime : ℕ
  exponent : ℕ
  test : Test

def provenFactors : List Factor → Prop
  | [] => True
  | f::fs => f.prime.Prime ∧ provenFactors fs

def lucasCheck (p a : ℕ) (top : List ℕ) (fs : List Factor) : Bool :=
  decide (1<p ∧ (fs.map (fun f => f.prime^f.exponent)).prod=p-1) &&
    (trace p a top (p-1) 1 && fs.all (fun f =>
      decide (f.test.residue < p ∧ f.test.residue ≠ 1) &&
        trace p a f.test.halves ((p-1)/f.prime) f.test.residue))

private theorem picks {q : ℕ} (hq : q.Prime) (fs : List Factor) (primes : provenFactors fs)
    (hit : q ∣ (fs.map (fun f => f.prime^f.exponent)).prod) : ∃ f∈fs, f.prime=q := by
  induction fs with
  | nil => simp [hq.not_dvd_one] at hit
  | cons f fs ih =>
    rcases hq.dvd_mul.mp (by simpa using hit : q∣f.prime^f.exponent*(fs.map (fun z => z.prime^z.exponent)).prod) with h|h
    · exact ⟨f,List.mem_cons_self ..,((Nat.prime_dvd_prime_iff_eq hq primes.1).mp (hq.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨g,mem,eq⟩ := ih primes.2 h
      exact ⟨g,List.mem_cons_of_mem _ mem,eq⟩

theorem lucas_sound (p a : ℕ) (top : List ℕ) (fs : List Factor) (primes : provenFactors fs)
    (ok : lucasCheck p a top fs=true) : p.Prime := by
  simp only [lucasCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,fac⟩,first,tests⟩ := ok
  apply lucas_primality p (a:ZMod p)
  · simpa using (trace_sound _ _ _ _ _ first).symm
  · intro q hq hd
    obtain ⟨f,mem,rfl⟩ := picks hq fs primes (fac.symm ▸ hd)
    have t := List.all_eq_true.mp tests f mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    intro h
    have eq := (trace_sound _ _ _ _ _ t.2).trans h
    have mod : f.test.residue ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using eq)
    exact t.1.2 (mod.eq_of_lt_of_lt t.1.1 hp)

end A066023.Pratt
