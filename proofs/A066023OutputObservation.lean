import A066023OutputFibreTop

/-! One coefficient per positive layer, two on the final layer. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P : Bi} {S : Finset ℕ} {a : ℕ → ℕ} {q : ℕ}

theorem WeightLE.input_at {j w : ℕ} (hw : WeightLE P w) :
    (P.coeff j).natDegree ≤ w-2*j := by
  by_cases h : P.coeff j = 0
  · simp [h]
  have := hw.coeff h
  omega

theorem Jets.equality_low (hj : Jets P S a) (hs : S ⊆ range 7)
    (hn : ¬ C (sPoly 7) ∣ P) (hq : q = ∑ i ∈ S, a i) (hw : WeightLE P (2*q)) :
    ∀ i ∈ S, 3 < i → a i = 0 := by
  intro i hi hi'
  by_contra h
  have hpos := Nat.pos_of_ne_zero h
  have hdeg := hw.output
  have hd : P.natDegree ≤ q := by omega
  have hp : 0 < q := hq.symm ▸ (sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,hpos⟩)
  obtain ⟨hm,hl⟩ := markSum_large (a := a) ⟨i,hi,hi',hpos⟩
  have h1 := hw.input_at (j := q-1)
  have h2 := hw.input_at (j := q)
  have h3 : (markSum S a).natDegree ≤ 5 := markSum_bound (fun _ h => Nat.le_of_lt_succ
    (mem_range.mp (hs h)))
  have := hj.top_degree hs hn hq hd hp hm (by omega) (by omega)
  omega

def testIndex (S : Finset ℕ) : ℕ := if ∀ i ∈ S, i ≤ 4 then 0 else 1

theorem Jets.observe (hj : Jets P S a) (hs : S ⊆ range 7)
    (hhigh : ∃ i ∈ S, 4 ≤ i) (ha : ∀ i ∈ S, 0 < a i)
    (hq : q = ∑ i ∈ S, a i) (hw : WeightLE P (2*q+1))
    (hz : (P.coeff q).coeff (testIndex S) = 0) : C (sPoly 7) ∣ P := by
  by_contra hn
  obtain ⟨i,hi,hhi⟩ := hhigh
  have hp : 0 < q := hq.symm ▸ (sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,ha i hi⟩)
  have hd : P.natDegree ≤ q := by have := hw.output; omega
  have ht := (hj.fibre_top hs hn hq hd).2.1
  have h1 := hw.input_at (j := q-1)
  have h2 := hw.input_at (j := q)
  unfold testIndex at hz
  split_ifs at hz with hk
  · obtain ⟨hm,hl⟩ := markSum_large (j := 3) (a := a) ⟨i,hi,hhi,ha i hi⟩
    have h3 : (markSum S a).natDegree ≤ 3 := markSum_bound hk
    have ht' := hj.top_degree hs hn hq hd hp hm (by omega) (by omega)
    have h0 : (P.coeff q).natDegree = 0 := by omega
    exact ht ((eq_C_of_natDegree_eq_zero h0).trans (by rw [hz,_root_.map_zero]))
  · push Not at hk
    obtain ⟨k,hk,hk'⟩ := hk
    obtain ⟨hm,hl⟩ := markSum_large (a := a) ⟨k,hk,hk',ha k hk⟩
    have h3 : (markSum S a).natDegree ≤ 5 := markSum_bound (fun _ h => Nat.le_of_lt_succ
      (mem_range.mp (hs h)))
    have h0 : (P.coeff q).natDegree = 0 := by
      by_contra he
      rw [show 1 = (P.coeff q).natDegree by omega,coeff_natDegree] at hz
      exact (leadingCoeff_ne_zero.mpr ht) hz
    have := hj.top_degree hs hn hq hd hp hm (by omega) (by omega)
    omega

theorem Jets.bottom (hj : Jets P S a) (hs : S ⊆ range 7) (hc : S.card = 3)
    (ha : ¬ ∀ i ∈ S, 0 < a i) (hq : q = ∑ i ∈ S, a i) (hw : WeightLE P (2*q+1))
    (h₀ : (P.coeff q).coeff 0 = 0) (h₁ : (P.coeff q).coeff 1 = 0) : P = 0 := by
  by_contra h
  have hd : P.natDegree ≤ q := by have := hw.output; omega
  have ht : P.coeff q = 0 := by
    have h2 := hw.input_at (j := q)
    ext j
    rw [coeff_zero]
    rcases j with _ | (_ | j)
    · exact h₀
    · exact h₁
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hf : C (sPoly 7) ∣ P := by
    by_contra hn
    exact (hj.fibre_top hs hn hq hd).2.1 ht
  obtain ⟨Q,rfl⟩ := hf
  have hne : Q ≠ 0 := fun he => h (by rw [he,mul_zero])
  rw [hq] at hw
  exact ha (Jets.forces_positive hs hc hne hj hw)

end A066023.OutputDegree
