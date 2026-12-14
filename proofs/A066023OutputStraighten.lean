import A066023OutputPivot

/-! Eliminate overweight terms, except the single excess coefficient
at each T-degree congruent to 2 modulo 3 below 3b. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {S : Finset ℕ} {b c K i j : ℕ} {P : Bi} {p q : ℕ → ℕ → Prop}

def Allowed (b i j : ℕ) := i+2*j ≤ 6*b+2 ∨ i < 6*(b-j/3)

theorem allowed_excess (ha : Allowed b i j) (hw : 6*b+2 < i+2*j) :
    i+2*j = 6*b+3 ∧ j/3 < b ∧ j = 3*(j/3)+2 := by
  unfold Allowed at ha
  omega

theorem Expansion.replace (h : Expansion c p P K) (I : Ideal Bi)
    (f : ∀ a d, p a d → ∃ Q, term a d - Q ∈ I ∧ Expansion c q Q (c^(a+6*d))) :
    ∃ Q, P-Q ∈ I ∧ Expansion c q Q K := by
  induction h with
  | zero => exact ⟨0,by simp,.zero⟩
  | atom he => exact f _ _ he
  | neg _ ih =>
    obtain ⟨Q,hQ,he⟩ := ih
    exact ⟨-Q,by convert I.neg_mem hQ using 1; ring,.neg he⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨Q,hQ,he⟩ := h₁
    obtain ⟨R,hR,hf⟩ := h₂
    exact ⟨Q+R,by rw [add_sub_add_comm]; exact I.add_mem hQ hR,.add he hf⟩
  | le _ hl ih =>
    obtain ⟨Q,hQ,he⟩ := ih
    exact ⟨Q,hQ,he.le hl⟩

theorem straighten (hb : 2 ≤ b) (hs : S ⊆ range 7) (hn : S.card = 3) (h : ℕ)
    (hp : Expansion (baseCost b) (Lower h) P K) :
    ∃ Q, P-Q ∈ conditions S ^ b ∧
      Expansion (baseCost b) (fun i j => Lower h i j ∧ Allowed b i j) Q K := by
  induction h using Nat.strong_induction_on generalizing P K with
  | h h ih =>
    apply hp.replace
    intro i j hij
    by_cases ha : Allowed b i j
    · exact ⟨term i j,by simp,.atom ⟨hij,ha⟩⟩
    obtain ⟨E,hE,hc⟩ := pivot_relation (j := j) (i := i) hb hs hn
      (by unfold Allowed at ha; omega)
    obtain ⟨Q,hQ,he⟩ := ih (i+6*j) hij hc
    refine ⟨-Q,?_,(he.mono ?_).neg⟩
    · convert (conditions S ^ b).sub_mem hE hQ using 1
      ring
    · exact fun a d had => ⟨lt_trans had.1 hij,had.2⟩

def ColumnAt (S : Finset ℕ) (b i j : ℕ) (P : Bi) : Prop :=
  P ∈ conditions S ^ b ∧ (P.coeff j).coeff i = 1 ∧
    (∀ a d, (P.coeff d).coeff a ≠ 0 → a+6*d ≤ i+6*j ∧ Allowed b a d) ∧
    height P ≤ 2*(baseCost b)^(i+6*j)

theorem straight_column (hb : 2 ≤ b) (hs : S ⊆ range 7) (hn : S.card = 3)
    (hi : 6*(b-j/3) ≤ i) (hw : i+2*j ≤ 6*b+2) : ∃ P, ColumnAt S b i j P := by
  obtain ⟨E,hE,he⟩ := pivot_relation hb hs hn hi
  obtain ⟨Q,hQ,hq⟩ := straighten hb hs hn _ he
  have h : Expansion (baseCost b) (fun a d => a+6*d ≤ i+6*j ∧ Allowed b a d)
      (term i j + Q) (2*(baseCost b)^(i+6*j)) := by
    rw [two_mul]
    exact .add (.atom ⟨le_rfl,Or.inl hw⟩)
      (hq.mono fun _ _ had => ⟨Nat.le_of_lt had.1,had.2⟩)
  refine ⟨term i j + Q,?_,?_,fun _ _ ha => h.support ha,?_⟩
  · convert (conditions S ^ b).sub_mem hE hQ using 1
    ring
  · have hz : (Q.coeff j).coeff i = 0 := by
      by_contra hn
      exact lt_irrefl _ (hq.support hn).1
    rw [coeff_add,coeff_add,hz,add_zero,term_coeff,if_pos ⟨rfl,rfl⟩]
  · exact Finset.sup_le fun j _ => Finset.sup_le fun i _ => h.coeff (baseCost_pos hb) i j

end A066023.OutputDegree

