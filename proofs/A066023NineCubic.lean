import A066023NineSwap

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "K" => CurveResidue

def ninePoly (a b c : K) : K[X] := C a*X^3+C b*X+C c

theorem nine_two : (2:K) ≠ 0 := by
  simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F K).injective).mpr
    (by decide : (2:F) ≠ 0)

theorem nine_cubic {T : K[X]} (deg : T.natDegree = 3) {r : K} (rn : r ≠ 0)
    (val : T.eval r = T.eval (-r))
    (der : ((derivative T).eval r)^2 = ((derivative T).eval (-r))^2) :
    ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ T = ninePoly a b c ∧
      (derivative T).eval r = (derivative T).eval (-r) := by
  let a := T.coeff 3
  let b := T.coeff 1
  let c := T.coeff 0
  let d := T.coeff 2
  have an : a ≠ 0 := by
    unfold a
    rw [←deg,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at deg; omega
  have eq : T = C a*X^3+C d*X^2+C b*X+C c := by
    have e := T.as_sum_range_C_mul_X_pow
    rw [deg] at e
    norm_num [Finset.sum_range_succ] at e
    exact e.trans (by unfold a b c d; ring)
  rw [eq] at val der
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C] at val
  have eb : b = -a*r^2 := by
    apply mul_left_cancel₀ (mul_ne_zero nine_two rn)
    linear_combination val
  have ed : derivative (C a*X^3+C d*X^2+C b*X+C c) =
      C a*(3*X^2)+C d*(2*X)+C b := by
    norm_num [derivative_add,derivative_C_mul,derivative_pow,map_ofNat]
  rw [ed] at der
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat,eb] at der
  have dn : d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nine_two) an)
      (pow_ne_zero 3 rn))
    linear_combination der
  refine ⟨a,b,c,an,by rw [eb]; exact mul_ne_zero (neg_ne_zero.mpr an) (pow_ne_zero _ rn),?_,?_⟩
  · rw [eq,dn,C_0,zero_mul,add_zero]; rfl
  · rw [eq,ed,dn]; simp

end
end A066023.Parametric
