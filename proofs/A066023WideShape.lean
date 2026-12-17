import A066023WideFunctional

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {b k : ℕ}
local notation "K" => CurveResidue

theorem wide_shape {P : K[X]} (pos : 0 < b) (hk : k < b) (deg : P.natDegree = b+k)
    (at1 : P.eval 1 = 0) (wt : ∀ i, P.coeff i ≠ 0 → i%b = k) :
    P = C (P.coeff (b+k))*(X^(b+k)-X^k) := by
  have eq : P = C (P.coeff (b+k))*X^(b+k)+C (P.coeff k)*X^k := by
    ext i
    rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    split
    · subst i; rw [if_neg (by omega),mul_one,mul_zero,add_zero]
    · split
      · subst i; rw [mul_zero,mul_one,zero_add]
      · rename_i h j
        simp only [mul_zero,zero_add]
        by_contra ne
        have le := le_natDegree_of_ne_zero ne
        have w := wt i ne
        by_cases less : i < b
        · rw [Nat.mod_eq_of_lt less] at w; omega
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at w
        omega
  rw [eq,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_X,one_pow,one_pow,
    mul_one,mul_one] at at1
  have low := eq_neg_of_add_eq_zero_right at1
  conv_lhs => rw [eq,low,map_neg,neg_mul]
  rw [mul_sub,sub_eq_add_neg]

theorem wide_shape_conflict {P B : K[X]} {n : ℤ} (hb : b = 2 ∨ b = 3 ∨ b = 6)
    (hk : 6*k ≤ 5*b) (deg : P.natDegree = b+k)
    (out : 6*B.natDegree ≤ 32*b) (at1 : P.eval 1 = 0) (val : B.eval 1 = 1)
    (wt : ∀ i, P.coeff i ≠ 0 →
      (diskIndex (wideGenerator b)^n)^i = diskIndex (wideGenerator b))
    (wb : ∀ i, B.coeff i ≠ 0 →
      (diskIndex (wideGenerator b)^n)^i = diskIndex (wideGenerator b))
    (pr : ∀ i, P.coeff i ^ 7 = P.coeff i)
    (br : ∀ i, B.coeff i ^ 7 = B.coeff i)
    (dv : P^7-P ∣ B^7-B) : False := by
  have nz : P.coeff (b+k) ≠ 0 := by
    rw [←deg,←leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  obtain ⟨pair,w⟩ := wide_char_table hb hk n (wt _ nz)
  have shape := wide_shape (by omega : 0 < b) (by omega : k < b) deg at1 (fun i z => w _ (wt i z))
  apply wide_obstruction pair B out val (fun i z => w _ (wb i z)) br
  apply dvd_trans _ dv
  conv_rhs => rw [shape,mul_pow,←map_pow,pr,←mul_sub]
  exact dvd_mul_left _ _


end
end A066023.Parametric
