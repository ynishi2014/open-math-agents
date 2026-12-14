import A066023HigherDerivative

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherCluster.contact {M : B.Model} (A : B.Output M) (zero : D.v = 0)
    {Q : CurveO[X]} {d : L} (le : ‖(7:L)‖ ≤ ‖d‖)
    (val : ∀ z, curveIn ((derivative A.V).eval z) = d*curveIn (Q.eval z))
    {i : Fin 6} (hi : i ∈ B.group) :
    ∃ (U T : CurveO[X]) (w : CurveO),
      curveIn w = (7:L)/d ∧
      M.poly = (X-C (B.point hi 0))*U ∧ IsUnit (U.eval (B.point hi 0)) ∧
      A.V-C (curveKappa D.pu i) = localFactor (B.point hi)*T ∧
      (X-C (curveRed (B.point hi 0)))^7 ∣
        Q.map curveRed*(U.map curveRed)^7-C (curveRed w)*((B.input M).map curveRed)^6*
          derivative ((B.input M).map curveRed)*T.map curveRed := by
  let P := B.input M
  let x := B.point hi
  have dn : d ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr (by norm_num : (7:L) ≠ 0)).trans_le le)
  have bound : ‖(7:L)/d‖ ≤ 1 := by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr dn),one_mul]; exact le
  let w := curveInt _ bound
  have van (a) : (localFactor (B.point hi)).eval (x a) = 0 := by
    unfold localFactor
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [x])
  obtain ⟨U,eu,unit⟩ := B.split M hi
  obtain ⟨T,et⟩ := curve_local_div (B.point_injective hi)
    (P := A.V-C (curveKappa D.pu i)) (fun a => by
      rw [eval_sub,eval_C,A.values,zero,pow_zero,mul_one,sub_self])
  obtain ⟨J,ej⟩ := curve_local_div (B.point_injective hi)
    (P := P^7-C ((B.mu M)^7)) (fun a => by
      rw [eval_sub,eval_C,eval_pow,sub_eq_zero]
      apply curveIn_inj
      unfold P
      rw [map_pow,map_pow,B.input_eval,B.point_eval,D.gt,mul_pow,←pow_mul,
        Nat.mul_comm a.val 7,pow_mul,D.pu.pow_eq_one,one_pow,mul_one]
      rfl)
  have jr : J.map curveRed = (U.map curveRed)^7 := by
    have e := congrArg (Polynomial.map curveRed) ej
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,map_pow curveRed,map_pow,
      ←sub_pow_char,←Polynomial.map_C,←Polynomial.map_sub,show P-C (B.mu M) = M.poly from add_sub_cancel_right ..,
      eu,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,mul_pow,
      Polynomial.map_mul,B.pure_factor M curveRed hi,map_pow (C : CurveResidue →+* _),
      ←sub_pow_char] at e
    exact mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero _)) e.symm
  have e1 := congrArg derivative et
  rw [derivative_sub,derivative_C,sub_zero,derivative_mul] at e1
  have e2 := congrArg derivative ej
  rw [derivative_sub,derivative_C,sub_zero,derivative_pow,derivative_mul] at e2
  have ev (a) :
      (Q*J-C w*P^6*derivative P*T).eval (x a) = 0 := by
    have h1 := congrArg (eval (x a)) e1
    have h2 := congrArg (eval (x a)) e2
    simp only [eval_add,eval_mul,eval_C,eval_pow,van,zero_mul,add_zero] at h1 h2
    have cross : (derivative A.V).eval (x a)*J.eval (x a) =
        (7:CurveO)*P.eval (x a)^6*(derivative P).eval (x a)*T.eval (x a) := by
      rw [h1,mul_right_comm _ (T.eval (x a)) (J.eval (x a))]
      simpa only [Nat.cast_ofNat,show 7-1 = (6:ℕ) from rfl,mul_assoc] using
        congrArg (fun t => t*T.eval (x a)) h2.symm
    have e := congrArg curveIn cross
    simp only [map_mul,map_pow,map_ofNat,val] at e
    rw [eval_sub,sub_eq_zero]
    apply curveIn_inj
    simp only [eval_mul,eval_pow,eval_C,map_mul,map_pow,w,curveInt_val]
    apply mul_left_cancel₀ dn
    rw [←mul_assoc,←mul_assoc d,←mul_assoc d,←mul_assoc d,mul_div_cancel₀ _ dn]
    exact e
  have e := Polynomial.map_dvd curveRed (curve_local_div (B.point_injective hi) ev)
  rw [B.pure_factor M curveRed hi,map_pow (C : CurveResidue →+* _),←sub_pow_char,
    Polynomial.map_sub,Polynomial.map_mul,jr,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,←derivative_map] at e
  exact ⟨U,T,w,rfl,eu,unit 0,et,e⟩

end
end A066023.Parametric
