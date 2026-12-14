import A066023CurveTraceMoments

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

/-- The seven values must be one geometric progression if the input
is integral, the branch reduces to X^7 and π² times the output is integral. -/
theorem curve_trace_affine {u : L} (pu : IsPrimitiveRoot u 7)
    {x : Fin 7 → CurveO} (pure : (localFactor x).map curveMod = X^7)
    (P H : CurveO[X]) (f : Fin 7 → Fin 7)
    (g : ∀ a, curveIn (P.eval (x a)) = u^a.val)
    (h : ∀ a, curveIn (H.eval (x a)) = (u-1)^2*u^(f a).val) :
    ∃ v : F, ∀ a, ((f a).val:F) = (f 0).val + v*a.val := by
  let v : F := ((f 1).val:F)-(f 0).val
  let k := (-v).val
  let j := (-((f 0).val:F)).val
  let b (a : Fin 7) := (⟨((f a).val + a.val*k + j)%7,by omega⟩ : Fin 7)
  have cb (a) : ((b a).val:F) = (f a).val - v*a.val - (f 0).val := by
    unfold b k j
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    ring
  have castzero : ∀ i : Fin 7, (i.val:F) = 0 ↔ i = 0 := by decide
  have z0 : b 0 = 0 := (castzero _).mp (by rw [cb]; simp)
  have z1 : b 1 = 0 := (castzero _).mp (by rw [cb]; simp [v])
  have zz : ‖∑ a, (u-1)^2*u^(b a).val‖ ≤ (7:ℝ)⁻¹ := by
    have t := curve_branch_trace pure P H f g h k
    have e (a) : (u-1)^2*u^(b a).val = (u-1)^2*u^((f a).val+a.val*k)*u^j := by
      rw [mul_assoc,←pow_add]
      exact congrArg ((u-1)^2 * ·) (curve_exp_mod pu (by simp [b]))
    simp only [e,←Finset.sum_mul,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg u)
      (curveIn_bound (curveRoot pu)))).trans t
  have all := curve_trace_const pu b z0 z1 zz
  refine ⟨v,fun a => ?_⟩
  have e := cb a
  rw [all] at e
  simp only [Fin.val_zero,Nat.cast_zero] at e
  linear_combination -e

end
end A066023.Parametric
