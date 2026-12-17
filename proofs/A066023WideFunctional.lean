import A066023WideTable

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


local notation "K" => CurveResidue
local notation "ι" => algebraMap F K

def wideFunctional (b k : ℕ) : K[X] →ₗ[K] K :=
  Polynomial.lsum (fun i => (ι (wideRow b k i)) • LinearMap.id)

variable {b k : ℕ}

theorem wide_on_power (x : K) (i : ℕ) :
    wideFunctional b k (C x*X^i) = ι (wideRow b k i)*x := by
  rw [wideFunctional,lsum_apply,C_mul_X_pow_eq_monomial,sum_monomial_index]
  · rfl
  · simp

theorem wide_on_multiple (pos : 0 < b) (Q : K[X]) :
    wideFunctional b k (((X^(b+k)-X^k)^7-(X^(b+k)-X^k))*Q) = 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add,map_add,hp,hq,add_zero]
  | monomial r x =>
    rw [←C_mul_X_pow_eq_monomial,mul_comm,sub_pow_char,←pow_mul,←pow_mul,Nat.mul_comm _ 7,Nat.mul_comm k 7]
    simp only [mul_sub,mul_assoc,←pow_add,Nat.add_comm r,map_sub,wide_on_power]
    rw [←sub_mul,←sub_mul,←map_sub,←map_sub,wide_recurrence pos,sub_self]

theorem wide_on_output (pair : widePair b k) (B : K[X])
    (deg : 6*B.natDegree ≤ 32*b)
    (weight : ∀ i, B.coeff i ≠ 0 → i%b = k)
    (prime : ∀ i, B.coeff i ^ 7 = B.coeff i) :
    wideFunctional b k (B^7-B) = -B.eval 1 := by
  have pos : 0 < b := by unfold widePair at pair; omega
  have tbl := wide_check pair
  simp only [wideCheck,List.all_eq_true,List.mem_range] at tbl
  let n := 32*b/6+1
  have e := B.as_sum_range_C_mul_X_pow' (show B.natDegree < n by unfold n; omega)
  rw [e,sum_pow_char,←Finset.sum_sub_distrib,map_sum,eval_finsetSum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases nz : B.coeff i = 0
  · simp [nz]
  have hi := Finset.mem_range.mp hi
  have r := tbl i hi
  rw [weight i nz,bne_self_eq_false,Bool.false_or,beq_iff_eq,
    wide_aux _ _ _ _ (by unfold n at hi; omega),wide_aux _ _ _ _ (by unfold n at hi; omega)] at r
  rw [mul_pow,←map_pow,prime,←pow_mul,Nat.mul_comm i 7,map_sub,wide_on_power,wide_on_power,
    ←sub_mul,←map_sub,r,map_neg,map_one,neg_one_mul,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]

theorem wide_obstruction (pair : widePair b k) (B : K[X])
    (deg : 6*B.natDegree ≤ 32*b) (at1 : B.eval 1 = 1)
    (weight : ∀ i, B.coeff i ≠ 0 → i%b = k)
    (prime : ∀ i, B.coeff i ^ 7 = B.coeff i)
    (dv : (X^(b+k)-X^k)^7-(X^(b+k)-X^k) ∣ B^7-B) : False := by
  obtain ⟨Q,e⟩ := dv
  have c := wide_on_output pair B deg weight prime
  rw [e,wide_on_multiple (by unfold widePair at pair; omega),at1] at c
  exact neg_ne_zero.mpr one_ne_zero c.symm


end
end A066023.Parametric
