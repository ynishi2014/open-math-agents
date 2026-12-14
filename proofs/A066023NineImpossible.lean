import A066023NineHigh

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "K" => CurveResidue

theorem nine_impossible {P Q : K[X]} {w a b c ρ : K} (dp : P.natDegree = 3)
    (dq : Q.natDegree ≤ 8) (nq : Q ≠ 0) (nd : derivative P ≠ 0)
    (form : P = ninePoly a b c) (an : a ≠ 0) (cn : c ≠ 0)
    (dvd : X^14-C ρ ∣ Q-C w*P^6*derivative P) : False := by
  have wn : w ≠ 0 := by
    intro z
    rw [z,C_0,zero_mul,zero_mul,sub_zero] at dvd
    have le := natDegree_le_of_dvd dvd nq
    rw [natDegree_X_pow_sub_C] at le
    omega
  let T := (C b*X+C c)^7
  have dt : T.natDegree ≤ 7 := by
    unfold T; rw [natDegree_pow]
    have l : (C b*X+C c).natDegree ≤ 1 := by compute_degree
    omega
  have pow : P^7 = C (a^7)*X^21+T := by
    rw [form,ninePoly,add_assoc,add_pow_char,mul_pow,←pow_mul,map_pow]
  obtain ⟨R,e⟩ := dvd
  have h := nine_high dp dq dt pow e
  have cop : IsCoprime P X := by
    have u : IsUnit (P.eval 0) := by simpa [form,ninePoly] using isUnit_iff_ne_zero.mpr cn
    simpa using (curve_coprime_unit_eval P 0 u).symm
  have unit : IsUnit (C w * C (a^7)) :=
    ((isUnit_iff_ne_zero.mpr wn).map C).mul (((isUnit_iff_ne_zero.mpr an).pow 7).map C)
  have all : IsCoprime P (C w*C (a^7)*X^7) :=
    (isCoprime_mul_unit_left_right unit _ _).mpr cop.pow_right
  have div : P ∣ derivative P := all.dvd_of_dvd_mul_left ⟨-R,by linear_combination h⟩
  exact (natDegree_derivative_lt (by omega : P.natDegree ≠ 0)).not_ge
    (natDegree_le_of_dvd div nd)

end
end A066023.Parametric
