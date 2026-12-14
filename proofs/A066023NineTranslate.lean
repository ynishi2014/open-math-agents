import A066023NineImpossible

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "K" => CurveResidue

theorem nine_translate {P Q : K[X]} {w a b c m r x y : K} (dp : P.natDegree = 3)
    (dq : Q.natDegree ≤ 8) (nq : Q ≠ 0) (nd : (derivative P).eval x ≠ 0)
    (hx : x = r+m) (hy : y = -r+m) (ne : x ≠ y)
    (form : P.comp (X+C m) = ninePoly a b c) (an : a ≠ 0) (cn : c ≠ 0)
    (dx : (X-C x)^7 ∣ Q-C w*P^6*derivative P)
    (dy : (X-C y)^7 ∣ Q-C w*P^6*derivative P) : False := by
  let Z := X+C m
  have der : derivative (P.comp Z) = (derivative P).comp Z := by
    unfold Z; rw [derivative_comp,derivative_add,derivative_C,derivative_X,add_zero,one_mul]
  have nz : Q.comp Z ≠ 0 := by
    intro e
    have h := congrArg (fun T : K[X] => T.comp (X-C m)) e
    change (Q.comp (X+C m)).comp _ = (0 : K[X]).comp _ at h
    rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,zero_comp] at h
    contradiction
  have dn : derivative (P.comp Z) ≠ 0 := by
    intro e
    apply nd
    rw [der] at e
    have t := congrArg (eval r) e
    unfold Z at t
    rwa [eval_comp,eval_add,eval_X,eval_C,←hx,eval_zero] at t
  apply nine_impossible (P := P.comp Z) (Q := Q.comp Z) (w := w) (ρ := (r^2)^7)
    (by unfold Z; rw [natDegree_comp,natDegree_X_add_C,mul_one,dp])
    ((higher_shift_degree ..).trans dq) nz dn form an cn
  obtain ⟨R,eq⟩ := nine_pair_dvd ne dx dy
  refine ⟨R.comp Z,?_⟩
  have e := congrArg (fun T : K[X] => T.comp Z) eq
  simp only [sub_comp,mul_comp,C_comp,X_comp,pow_comp] at e
  rw [der,e,←mul_pow,show (Z-C x)*(Z-C y) = X^2-C (r^2) by
    unfold Z; rw [hx,hy,map_add,map_add,map_neg,map_pow]; ring,sub_pow_char,←pow_mul,←map_pow]

end
end A066023.Parametric
