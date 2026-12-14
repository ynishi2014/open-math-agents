import A066023OutputObservation

/-! At most b+2 integral linear measurements separate the elements
of the space of weight at most twice the total order plus one. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

def readCoeff (j k : ℕ) : Bi →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun P : Bi => (P.coeff j).coeff k
    map_zero' := by simp
    map_add' := by intro P Q; simp }

variable {P : Bi} {S : Finset ℕ} {a : ℕ → ℕ} {q b : ℕ}

def probe (s q i : ℕ) := readCoeff q (if i = 0 then 0 else 6*s+1)

theorem probe_zero (s i : ℕ) (hi : i ≤ 1) (hw : WeightLE P (2*q+1))
    (hz : probe s q i (C (sPoly 7)^s * P) = 0) : (P.coeff q).coeff i = 0 := by
  change ((C (sPoly 7)^s * P).coeff q).coeff (if i = 0 then 0 else 6*s+1) = 0 at hz
  rw [← map_pow, coeff_C_mul] at hz
  by_cases h : i = 0
  · rw [h, if_pos rfl, coeff_zero_eq_eval_zero, eval_mul, eval_pow] at hz
    rw [← coeff_zero_eq_eval_zero, mark_coeff] at hz
    simpa [h, coeff_zero_eq_eval_zero] using hz
  rw [if_neg h] at hz
  have he : i = 1 := by omega
  subst i
  by_contra hc
  have hne : P.coeff q ≠ 0 := fun e => hc (by rw [e,coeff_zero])
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (by have := hw.input_at (j := q); omega) hc
  have hn := pow_ne_zero s F_prime.ne_zero
  have ht : ((sPoly 7)^s * P.coeff q).natDegree = 6*s+1 := by
    rw [natDegree_mul hn hne, natDegree_pow, F_degree, hd, Nat.mul_comm]
  rw [← ht, coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hn hne)) hz

theorem probes_shifted (hs : S ⊆ range 7) (hc : S.card = 3)
    (hh : ∃ i ∈ S, 4 ≤ i) (s b : ℕ) (ha : ∀ i ∈ S, a i ≤ b) :
    ∃ f : Fin (b+2) → Bi →ₗ[ℤ] ℤ, ∀ P : Bi, Jets P S a →
      WeightLE P (2*(∑ i ∈ S, a i)+1) →
      (∀ j, f j (C (sPoly 7)^s * P) = 0) → P = 0 := by
  induction b using Nat.strong_induction_on generalizing s a with
  | h b ih =>
    let q := ∑ i ∈ S, a i
    by_cases hp : ∀ i ∈ S, 0 < a i
    · have hb : 0 < b := by
        obtain ⟨i,hi,_⟩ := hh
        exact lt_of_lt_of_le (hp i hi) (ha i hi)
      obtain _ | b := b
      · omega
      obtain ⟨f,hf⟩ := ih b (by omega) (a := dropOne a) (s+1)
        (fun i hi => by unfold dropOne; have := ha i hi; omega)
      refine ⟨Fin.cons (probe s q (testIndex S)) f, ?_⟩
      intro P hj hw hz
      have h0 := hz 0
      rw [Fin.cons_zero] at h0
      have ht : testIndex S ≤ 1 := by unfold testIndex; split <;> decide
      obtain ⟨Q,rfl⟩ := hj.observe hs hh hp rfl hw (probe_zero s _ ht hw h0)
      by_cases hQ : Q = 0
      · rw [hQ,mul_zero]
      have hsum := sum_drop_eq hp
      have hv := (hw.removeF hQ).2
      have he := hf Q hj.removeF (hv.mono (by omega)) (by
        intro j
        have hz' := hz j.succ
        rw [Fin.cons_succ] at hz'
        rwa [pow_succ,mul_assoc])
      rw [he,mul_zero]
    · refine ⟨fun j => probe s q (if j.val = 0 then 0 else 1), ?_⟩
      intro P hj hw hz
      exact hj.bottom hs hc hp rfl hw (probe_zero s 0 (by decide) hw (hz ⟨0,by omega⟩))
        (probe_zero s 1 (by decide) hw (hz ⟨1,by omega⟩))

theorem jets_probes (hs : S ⊆ range 7) (hc : S.card = 3)
    (hh : ∃ i ∈ S, 4 ≤ i) (ha : ∀ i ∈ S, a i ≤ b) :
    ∃ f : Fin (b+2) → Bi →ₗ[ℤ] ℤ, ∀ P : Bi, Jets P S a →
      WeightLE P (2*(∑ i ∈ S, a i)+1) → (∀ j, f j P = 0) → P = 0 := by
  simpa using probes_shifted hs hc hh 0 b ha

end A066023.OutputDegree

