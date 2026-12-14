import A066023DegreeSevenGrid

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

/-- The sum of evaluations vanishes when the branch polynomial
reduces to X^7. This holds over rings with zero divisors. -/
theorem curve_trace_zero {S : Type*} [CommRing S] [Nontrivial S] [CharP S 7]
    (x : Fin 7 → S) (pure : ∏ i, (X-C (x i)) = X^7) (Q : S[X]) :
    ∑ i, Q.eval (x i) = 0 := by
  let P (i : Fin 7) := ∏ j ∈ Finset.univ.erase i, (X-C (x j))
  have dp (i : Fin 7) : (P i).coeff 6 = 1 := by
    have d : (P i).natDegree = 6 := by
      unfold P
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp
    rw [←d,coeff_natDegree]
    exact (monic_prod_X_sub_C _ _).leadingCoeff
  have vanish : ∑ i, P i = 0 := by
    have e := congrArg derivative pure
    rw [derivative_prod_finset,derivative_X_pow] at e
    simpa [P,show (7:S) = 0 by exact_mod_cast CharP.cast_eq_zero S 7] using e
  have div : X^7 ∣ ∑ i, P i * (Q-C (Q.eval (x i))) := by
    apply Finset.dvd_sum
    intro i _
    rw [←pure,←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_dvd_mul_left _ X_sub_C_dvd_sub_C_eval
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,vanish,zero_mul,zero_sub] at div
  have d := X_pow_dvd_iff.mp (dvd_neg.mp div) 6 (by decide)
  simpa [finsetSum_coeff,coeff_mul_C,dp] using d

theorem curve_branch_trace {u : L}
    {x : Fin 7 → CurveO} (pure : (localFactor x).map curveMod = X^7)
    (P H : CurveO[X]) (f : Fin 7 → Fin 7)
    (g : ∀ a, curveIn (P.eval (x a)) = u^a.val)
    (h : ∀ a, curveIn (H.eval (x a)) = (u-1)^2*u^(f a).val)
    (k : ℕ) :
    ‖∑ a : Fin 7, (u-1)^2*u^((f a).val+a.val*k)‖ ≤ (7:ℝ)⁻¹ := by
  let Q := H*P^k
  have e (a) : curveIn (Q.eval (x a)) = (u-1)^2*u^((f a).val+a.val*k) := by
    unfold Q
    rw [eval_mul,eval_pow,map_mul,map_pow,h,g,pow_add,pow_mul,mul_assoc]
  simp only [←e]
  rw [←map_sum,←curveMod_zero,map_sum]
  have p : ∏ a, (X-C (curveMod (x a))) = X^7 := by
    simpa [localFactor,Polynomial.map_prod] using pure
  simpa only [eval_map,eval₂_at_apply] using curve_trace_zero _ p (Q.map curveMod)

end
end A066023.Parametric
