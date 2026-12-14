import A066023CurveBranchTrace

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "S" => CurveModSeven

private theorem trace_expand (t : S) (nil : t^6 = 0) (n : Fin 7) :
    t^2 * (1+t)^n.val = t^2 + (n.val:S)*t^3 +
      (n.val.choose 2:S)*t^4 + (n.val.choose 3:S)*t^5 := by
  have n7 : t^7 = 0 := by rw [pow_succ t 6,nil,zero_mul]
  have n8 : t^8 = 0 := by rw [show 8 = 7+1 by decide,pow_succ,n7,zero_mul]
  fin_cases n <;> norm_num [Nat.choose] <;> ring_nf <;> simp [nil,n7,n8]

theorem curve_trace_independent {u : L} (pu : IsPrimitiveRoot u 7)
    (a b c : F) (t : S) (e : t = curveMod (curveRoot pu)-1)
    (zero : algebraMap F S a*t^3 + algebraMap F S b*t^4 + algebraMap F S c*t^5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let P := C a*X^3+C b*X^4+C c*X^5
  have low : P.natDegree ≤ 5 := by unfold P; compute_degree
  have d : (P.comp (X-1)).natDegree < 6 := by
    rw [natDegree_comp,←C_1,natDegree_X_sub_C]; omega
  have vanish := curve_mod_faithful pu _ d (by
    rw [aeval_comp, map_sub,aeval_X,map_one,←e]
    simpa [P] using zero)
  have eq := congrArg (fun Q : F[X] => Q.comp (X+1)) vanish
  change (P.comp (X-1)).comp (X+1) = (0 : F[X]).comp (X+1) at eq
  rw [comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_right,comp_X,zero_comp] at eq
  have h (i : ℕ) := congrArg (fun Q : F[X] => Q.coeff i) eq
  exact ⟨by simpa [P,coeff_X_pow] using h 3,by simpa [P,coeff_X_pow] using h 4,
    by simpa [P,coeff_X_pow] using h 5⟩

theorem curve_trace_moments {u : L} (pu : IsPrimitiveRoot u 7)
    (b : Fin 7 → Fin 7)
    (zero : ‖∑ a, (u-1)^2*u^(b a).val‖ ≤ (7:ℝ)⁻¹) :
    ∑ a, ((b a).val:F) = 0 ∧ ∑ a, ((b a).val.choose 2:F) = 0 ∧
    ∑ a, ((b a).val.choose 3:F) = 0 := by
  let t := curveMod (curveRoot pu)-1
  have eq : curveMod (∑ a, (curveRoot pu-1)^2 * curveRoot pu^(b a).val) = 0 := by
    rw [curveMod_zero,map_sum]
    simpa only [map_mul,map_pow,map_sub,map_one,show curveIn (curveRoot pu) = u from rfl]
      using zero
  apply curve_trace_independent pu _ _ _ t rfl
  rw [map_sum] at eq
  have nil : t^6 = 0 := (curve_nil_index pu 6).mpr le_rfl
  have e : curveMod (curveRoot pu) = 1+t := by unfold t; abel
  have tr (n : Fin 7) : curveMod ((curveRoot pu-1)^2 * curveRoot pu^n.val) =
      t^2 + (n.val:S)*t^3 + (n.val.choose 2:S)*t^4 + (n.val.choose 3:S)*t^5 := by
    rw [map_mul,map_pow,map_pow,map_sub,map_one,e,show 1+t-1=t by abel, trace_expand t nil]
  simp only [tr,Finset.sum_add_distrib,←Finset.sum_mul] at eq
  simpa [map_sum,Finset.sum_const,smul_eq_mul,show (7:S) = 0 by exact_mod_cast CharP.cast_eq_zero S 7]
    using eq

private def moment (n : ℕ) (x : F) : F := (x.val.choose n : ℕ)

set_option maxHeartbeats 1200000 in
private theorem five_check : ∀ a b c d : F,
    let e := -(a+b+c+d)
    moment 2 a + moment 2 b + moment 2 c + moment 2 d + moment 2 e = 0 →
    moment 3 a + moment 3 b + moment 3 c + moment 3 d + moment 3 e = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  decide

theorem curve_trace_const {u : L} (pu : IsPrimitiveRoot u 7)
    (b : Fin 7 → Fin 7) (b0 : b 0 = 0) (b1 : b 1 = 0)
    (zero : ‖∑ a, (u-1)^2*u^(b a).val‖ ≤ (7:ℝ)⁻¹) :
    ∀ a, b a = 0 := by
  obtain ⟨e,m,n⟩ := curve_trace_moments pu b zero
  let y (i) : F := (b i).val
  have cast (k : ℕ) (i) : ((b i).val.choose k : F) = moment k (y i) := by
    unfold moment y; rw [ZMod.val_natCast_of_lt (Fin.isLt _)]
  have sum (f : Fin 7 → F) : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
    simp [Fin.sum_univ_succ,add_assoc]
  rw [sum,b0,b1] at e
  have e6 : y 6 = -(y 2+y 3+y 4+y 5) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [y,add_comm,add_left_comm,add_assoc] using e
  have y0 : y 0 = 0 := by simp [y,b0]
  have y1 : y 1 = 0 := by simp [y,b1]
  simp only [cast,sum,y0,y1,show moment 2 0 = 0 by decide,show moment 3 0 = 0 by decide,
    zero_add,e6] at m n
  obtain ⟨h2,h3,h4,h5,h6⟩ := five_check _ _ _ _ m n
  have inj (i : Fin 7) : y i = 0 → b i = 0 :=
    (by decide : ∀ j : Fin 7, (j.val:F) = 0 → j = 0) _
  intro a
  apply inj
  fin_cases a
  · exact y0
  · exact y1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact e6.trans h6

end
end A066023.Parametric
