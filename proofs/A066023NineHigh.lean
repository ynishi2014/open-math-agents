import A066023NineContact

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "K" => CurveResidue

/-- After multiplication by P the degrees 14 and up come from the
leading term of P^7 alone. -/
theorem nine_high {P Q R T : K[X]} {w a ρ : K} (dp : P.natDegree = 3)
    (dq : Q.natDegree ≤ 8) (dt : T.natDegree ≤ 7)
    (pow : P^7 = C a*X^21+T)
    (e : Q-C w*P^6*derivative P = (X^14-C ρ)*R) :
    P*R + C w*C a*X^7*derivative P = 0 := by
  have dd : (derivative P).natDegree ≤ 2 := (natDegree_derivative_le _).trans (by omega)
  have up : (Q-C w*P^6*derivative P).natDegree ≤ 20 := by
    apply (natDegree_sub_le ..).trans
    refine max_le (by omega) ((natDegree_mul_le ..).trans ?_)
    have ub := natDegree_C_mul_le w (P^6)
    rw [natDegree_pow,dp] at ub
    omega
  have dr : R.natDegree ≤ 6 := by
    by_cases z : R = 0
    · simp [z]
    rw [e,(monic_X_pow_sub_C ρ (by decide : 14 ≠ 0)).natDegree_mul' z,
      natDegree_X_pow_sub_C] at up
    omega
  let D := P*R + C w*C a*X^7*derivative P
  have mul : X^14 * D = P*Q-C w*T*derivative P + C ρ*P*R := by
    unfold D
    linear_combination -P*e - C w*derivative P*pow
  have small : (X^14*D).natDegree ≤ 11 := by
    rw [mul]
    apply (natDegree_add_le ..).trans
    refine max_le ((natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans (by omega))
      ((natDegree_mul_le ..).trans ?_))) ((natDegree_mul_le ..).trans ?_)
    · have := natDegree_C_mul_le w T; omega
    · have := natDegree_C_mul_le ρ P; omega
  change D = 0
  by_contra h
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h,natDegree_X_pow] at small; omega

end
end A066023.Parametric
