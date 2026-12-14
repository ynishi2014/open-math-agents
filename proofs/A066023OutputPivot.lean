import A066023OutputLeading

/-! Triangular relations in the b-th power of the block ideal. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {S : Finset ℕ} {P : Bi} {i j b c t k : ℕ}

theorem Lead.pow (h : Lead c i j t P) (hc : 0 < c) (hk : 2*t*k ≤ c) :
    Lead c (k*i) (k*j) (2*t*k) (P^k) := by
  induction k with
  | zero => simpa using Lead.one c
  | succ k ih =>
    rw [Nat.mul_succ] at hk
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,Nat.mul_succ]
    exact (ih (by omega)).mul h hc (by omega)

theorem lead_block (hc : 0 < c) (hs : S ⊆ range 7) (hf : 12*S.card ≤ c) :
    Lead c 0 S.card (12*S.card) (block S) := by
  induction S using Finset.induction_on with
  | empty => simpa [block] using Lead.one c
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hf ⊢
    have hd : 12*S.card ≤ c := by omega
    have h := ih (fun _ hx => hs (mem_insert_of_mem hx)) hd
    have he := h.mul (lead_linear hc (show a ≤ 6 from Nat.le_of_lt_succ
      (mem_range.mp (hs (mem_insert_self ..))))) hc hd
    rw [show block (insert a S) = block S * (X-C (sPoly a)) by
      rw [block,prod_insert ha,mul_comm]; rfl, Nat.mul_succ]
    exact he

def baseCost (b : ℕ) := (2*b)^4

theorem baseCost_large (hb : 2 ≤ b) : 72*b ≤ baseCost b := by
  have h := Nat.mul_le_mul_left b (Nat.pow_le_pow_left hb 3)
  unfold baseCost
  nlinarith

theorem baseCost_pos (hb : 2 ≤ b) : 0 < baseCost b := by unfold baseCost; positivity

/-- A monomial at or above the monic pivot can be replaced by terms of
strictly lower auxiliary weight without increasing the weighted cost. -/
theorem pivot_relation (hb : 2 ≤ b) (hs : S ⊆ range 7) (hn : S.card = 3)
    (hi : 6*(b-j/3) ≤ i) :
    ∃ E, term i j + E ∈ conditions S ^ b ∧
      Expansion (baseCost b) (Lower (i+6*j)) E ((baseCost b)^(i+6*j)) := by
  let k := min b (j/3)
  have hk : k ≤ b := min_le_left ..
  have hj : 3*k ≤ j := by unfold k; omega
  have he : 6*(b-k) ≤ i := by unfold k; omega
  have hc := baseCost_pos hb
  have hl := baseCost_large hb
  have hg := lead_block hc hs (by omega)
  rw [hn] at hg
  have h₁ := hg.pow (k := k) hc (by omega)
  have h₂ := (lead_cyclo hc).pow (k := b-k) hc (by omega)
  let U := term (i-6*(b-k)) (j-3*k)
  have h := (h₁.mul h₂ hc (by omega)).mul
    (Lead.atom (baseCost b) (i-6*(b-k)) (j-3*k)) hc (by omega)
  rw [show k*0+(b-k)*6+(i-6*(b-k)) = i by omega,
    show k*3+(b-k)*0+(j-3*k) = j by omega] at h
  obtain ⟨E,K,hE,hK,hcost⟩ := h
  refine ⟨E,?_,hK.le (Nat.le_of_mul_le_mul_left (hcost.trans (Nat.mul_le_mul_right _ ?_)) hc)⟩
  · rw [← hE,mul_comm _ (term ..),mul_comm (block S^k)]
    exact cycle_mem S b k U
  · omega

end A066023.OutputDegree

