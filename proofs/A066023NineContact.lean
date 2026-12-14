import A066023NineLinear

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven

local notation "K" => CurveResidue

theorem HigherCluster.nine_contact {M : B.Model} (A : B.Output M) (zero : D.v = 0)
    {Q : CurveO[X]} {d : L} (le : ‖(7:L)‖ ≤ ‖d‖)
    (val : ∀ z, curveIn ((derivative A.V).eval z) = d*curveIn (Q.eval z))
    {i : Fin 6} (hi : i ∈ B.group) {l : K}
    (lin : A.V.map curveRed-C (algebraMap F K (diskIndex i)) =
      (X-C (curveRed (B.point hi 0)))^7*C l) :
    let x := curveRed (B.point hi 0)
    let P := (B.input M).map curveRed
    (derivative P).eval x ≠ 0 ∧ ∃ w : CurveO, curveIn w = (7:L)/d ∧
      (X-C x)^7 ∣ C (((derivative P).eval x)^7)*Q.map curveRed -
        C (curveRed w*l)*P^6*derivative P := by
  intro x P
  obtain ⟨U,T,w,ew,eq,unit,et,contact⟩ := B.contact A zero le val hi
  have e : (derivative P).eval x = (U.map curveRed).eval x := by
    unfold P x
    rw [HigherCluster.input,Polynomial.map_add,Polynomial.map_C,derivative_add,derivative_C,
      add_zero,eq,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,
      derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  refine ⟨?_,w,ew,?_⟩
  · rw [e]; unfold x; rw [eval_map,eval₂_at_apply]; exact (unit.map curveRed).ne_zero
  have t : T.map curveRed = C l := by
    have h := congrArg (Polynomial.map curveRed) et
    rw [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_mul,B.pure_factor M curveRed hi,
      map_pow (C : K →+* K[X]),←sub_pow_char,curveKappa_red] at h
    rw [diskIndex,map_add,map_natCast,map_one] at lin
    exact mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero _)) (h.symm.trans lin)
  have div : (X-C x)^7 ∣ (U.map curveRed)^7-C (((derivative P).eval x)^7) := by
    rw [map_pow,←sub_pow_char]
    apply pow_dvd_pow_of_dvd
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,e,sub_self]
  rw [t] at contact
  obtain ⟨R,hr⟩ := contact
  obtain ⟨J,hj⟩ := div
  refine ⟨R-Q.map curveRed*J,?_⟩
  rw [map_mul]
  unfold P x at *
  linear_combination hr - Q.map curveRed*hj

end
end A066023.Parametric
