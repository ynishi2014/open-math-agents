import A066023OutputIndependent
import A066023OutputMatched

/-! Both sets of variables lead to H^6. The multiplier variables
have one less power of H in their box bound. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {d : ℕ}

theorem column_bound_power (hd : 0 < d) : columnBound d ≤ (2*d)^(384*d) := by
  have he : 2*(2*d) ≤ (2*d)^2 := by nlinarith
  have h := Nat.pow_le_pow_left he (96*(2*d))
  rw [← pow_mul,show 2*(96*(2*d)) = 384*d by omega] at h
  exact h

theorem dimensions_power (hd : 0 < d) : 3*numVars d ≤ (2*d)^7 := by
  unfold numVars numQ numA
  nlinarith [Nat.mul_le_mul_left d (Nat.one_le_pow 6 d hd)]

theorem box_power (hd : 0 < d) : boxBase d ≤ (2*d)^((7+384*d)*9) := by
  rw [pow_mul,pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (dimensions_power hd) (column_bound_power hd)) _

theorem budget_factors (hd : 0 < d) :
    (level d+1)^2 * numQ d * columnBound d + 2*(d+1)*(2*numA d) ≤
      (2*d)^(1+(7*3+384*d)) := by
  have hh := dimensions_power hd
  unfold numVars numQ numA at hh
  let A := (2*d)^7
  have h₁ : level d+1 ≤ A := by unfold A level; omega
  have h₂ : numQ d ≤ A := by unfold A numQ; omega
  have h₃ : 2*(d+1) ≤ A := by unfold A; omega
  have h₄ : 2*numA d ≤ A := by unfold A numA; omega
  have ha : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have he : 1 ≤ (2*d)^(384*d) := Nat.one_le_pow _ _ (by omega)
  have h₅ : A*A ≤ A^2*A*(2*d)^(384*d) := by
    rw [← sq]
    exact (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ he)
  calc
    _ ≤ A^2*A*(2*d)^(384*d) + A^2*A*(2*d)^(384*d) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h₂)
        (column_bound_power hd)) ((Nat.mul_le_mul h₃ h₄).trans h₅)
    _ = 2*(A^3*(2*d)^(384*d)) := by rw [← two_mul,pow_succ A 2]
    _ ≤ (2*d)*(A^3*(2*d)^(384*d)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold A; rw [pow_add,pow_one,pow_add,pow_mul (2*d) 7 3]

theorem matching_budget (hd : 0 < d) (H : ℕ) :
    (level d+1)^2 * (numQ d * (boxBase d * H^6 * columnBound d)) +
    2*((d+1)*H)*(numA d*(boxBase d*H^5)+numA d*(boxBase d*H^5)) ≤ matchedBudget d H := by
  calc
    _ = ((level d+1)^2 * numQ d * columnBound d + 2*(d+1)*(2*numA d)) * boxBase d * H^6 := by ring
    _ ≤ (2*d)^(1+(7*3+384*d)) * (2*d)^((7+384*d)*9) * H^6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (budget_factors hd) (box_power hd))
    _ ≤ _ := by
      rw [← pow_add,matchedBudget]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

end A066023.OutputDegree

