import A066023OutputWeightProduct

/-! Weighted bounds by expansion as a sum of signed monomials.
The auxiliary weight is i + 6j. The output bound uses i + 2j. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

def term (i j : ℕ) : Bi := C (X^i) * X^j

theorem term_mul (i j a b : ℕ) : term i j * term a b = term (i+a) (j+b) := by
  simp only [term,pow_add,map_mul]
  ring

theorem term_coeff (i j a b : ℕ) :
    ((term i j).coeff b).coeff a = if i=a ∧ j=b then 1 else 0 := by
  simp only [term, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all [coeff_X_pow]
  omega

inductive Expansion (c : ℕ) (p : ℕ → ℕ → Prop) : Bi → ℕ → Prop
  | zero : Expansion c p 0 0
  | atom {i j} : p i j → Expansion c p (term i j) (c^(i+6*j))
  | neg {P K} : Expansion c p P K → Expansion c p (-P) K
  | add {P Q K L} : Expansion c p P K → Expansion c p Q L → Expansion c p (P+Q) (K+L)
  | le {P K L} : Expansion c p P K → K ≤ L → Expansion c p P L

variable {p q r : ℕ → ℕ → Prop} {c K L i j : ℕ} {P Q : Bi}

theorem Expansion.mono (h : Expansion c p P K) (hp : ∀ a b, p a b → q a b) :
    Expansion c q P K := by
  induction h with
  | zero => exact .zero
  | atom h => exact .atom (hp _ _ h)
  | neg _ ih => exact .neg ih
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | le _ he ih => exact .le ih he

theorem Expansion.term_left (h : Expansion c q Q L)
    (hr : ∀ a b, q a b → r (i+a) (j+b)) :
    Expansion c r (term i j * Q) (c^(i+6*j) * L) := by
  induction h with
  | zero => rw [mul_zero,mul_zero]; exact .zero
  | @atom a b h =>
    rw [term_mul,← pow_add,show i+6*j+(a+6*b) = i+a+6*(j+b) by omega]
    exact .atom (hr a b h)
  | neg _ ih => rw [show ∀ x : Bi, term i j * (-x) = -(term i j * x) from fun x => by ring]; exact .neg ih
  | add _ _ h₁ h₂ => rw [mul_add,mul_add]; exact .add h₁ h₂
  | le _ he ih => exact .le ih (Nat.mul_le_mul_left _ he)

theorem Expansion.mul (h : Expansion c p P K) (g : Expansion c q Q L)
    (hr : ∀ i j a b, p i j → q a b → r (i+a) (j+b)) :
    Expansion c r (P*Q) (K*L) := by
  induction h with
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | atom h => exact g.term_left fun _ _ => hr _ _ _ _ h
  | neg _ ih => rw [show ∀ x : Bi, (-x)*Q = -(x*Q) from fun x => by ring]; exact .neg ih
  | add _ _ h₁ h₂ => rw [add_mul,add_mul]; exact .add h₁ h₂
  | le _ he ih => exact .le ih (Nat.mul_le_mul_right _ he)

theorem Expansion.support (h : Expansion c p P K) (he : (P.coeff j).coeff i ≠ 0) : p i j := by
  induction h with
  | zero => simp at he
  | atom h =>
    rw [term_coeff] at he
    split at he
    · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›; exact h
    · contradiction
  | neg _ ih => exact ih (by simpa using he)
  | add _ _ h₁ h₂ =>
    rw [coeff_add,coeff_add] at he
    by_cases h : p i j
    · exact h
    exact (he (by rw [not_not.mp (mt h₁ h),not_not.mp (mt h₂ h),add_zero])).elim
  | le _ _ ih => exact ih he

theorem Expansion.coeff (h : Expansion c p P K) (hc : 0 < c) (i j : ℕ) :
    ((P.coeff j).coeff i).natAbs ≤ K := by
  induction h with
  | zero => simp
  | atom h =>
    rw [term_coeff]
    split
    · exact Nat.one_le_pow _ _ hc
    · simp
  | neg _ ih => simpa using ih
  | add _ _ h₁ h₂ =>
    rw [coeff_add,coeff_add]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add h₁ h₂)
  | le _ he ih => exact ih.trans he

end A066023.OutputDegree

