import A066023WideRows

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


local notation "S" => CurveModSeven
variable {u : L} {p b : ℕ} {a : CurveO}

theorem wide_tau (pu : IsPrimitiveRoot u 7) : curveMod (curveUniform pu) = higherTau pu := by
  have eq : curveUniform pu = curveRoot pu-1 := by
    apply curveIn_inj; rw [map_sub,map_one]; rfl
  rw [eq,map_sub,map_one]

theorem wide_tau_zero (pu : IsPrimitiveRoot u 7) {d e : ℕ} (big : 6 ≤ e+d)
    (small : ‖curveIn a‖ ≤ ‖u-1‖^d) :
    higherTau pu^e * curveMod a = 0 := by
  rw [←wide_tau,←map_pow,←map_mul,curveMod_zero,map_mul,map_pow,norm_mul,norm_pow,curveUniform_val,
    ←curve_pi_norm pu]
  exact (mul_le_mul_of_nonneg_left small (pow_nonneg (norm_nonneg _) _)).trans
    (by rw [←pow_add]; exact pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le big)

theorem wide_product_zero (pu : IsPrimitiveRoot u 7) (hb : b = 2 ∨ b = 3 ∨ b = 6)
    (top : Bool) (hp : p < 11) {d e : ℕ} (big : 6 ≤ e+d+wideOrder b top p)
    (small : ‖curveIn a‖ ≤ ‖u-1‖^d) :
    higherTau pu^e * (wideFourier pu b top p*curveMod a) = 0 := by
  obtain ⟨w,eq⟩ := (curveO_dvd (x := curveUniform pu^d) (y := a)).mpr
    (by rw [map_pow,norm_pow,curveUniform_val]; exact small)
  rw [eq,map_mul,map_pow,wide_tau,←mul_assoc,←mul_assoc,mul_right_comm _ (wideFourier pu b top p),←pow_add,
    wide_annihilate pu hb top hp (e+d) big,zero_mul]

theorem wide_force (pu : IsPrimitiveRoot u 7) {P V : CurveO[X]} (hb : b = 2 ∨ b = 3 ∨ b = 6)
    (top : Bool) {r x : ℕ} (hx : x ≤ 6)
    (row : ∑ k : Fin 5, algebraMap F S (widePower b top (x+k.val))*
        curveMod (V.coeff (r+7*k.val)) =
      ∑ k : Fin 5, wideFourier pu b top (x+k.val)*curveMod (P.coeff (r+7*k.val)))
    (j : Fin 5) (unit : (P.map curveRed).coeff (r+7*j.val) ≠ 0)
    {d : ℕ} (ord : wideOrder b top (x+j.val) = d) (hd : d ≤ 5)
    (other : ∀ k : Fin 5, k ≠ j →
      ‖curveIn (P.coeff (r+7*k.val))‖ ≤ ‖u-1‖^(d+1-wideOrder b top (x+k.val))) :
    ∃ l : Fin 5, (x+l.val)%b = 0 ∧
      ‖u-1‖^(d+1) < ‖curveIn (V.coeff (r+7*l.val))‖ := by
  by_contra! no
  let e := 5-d
  have z := congrArg (fun t => higherTau pu^e*t) row
  simp only [Finset.mul_sum] at z
  have lhs (k : Fin 5) :
      higherTau pu^e*(algebraMap F S (widePower b top (x+k.val))*
        curveMod (V.coeff (r+7*k.val))) = 0 := by
    by_cases h : (x+k.val)%b = 0
    · rw [mul_left_comm,wide_tau_zero pu (e := e) (d := d+1) (by unfold e; omega) (no k h),mul_zero]
    rw [(wide_power_table hb top (by omega : x+k.val < 11)).mpr h,map_zero,zero_mul,mul_zero]
  simp only [lhs,Finset.sum_const_zero] at z
  rw [Finset.sum_eq_single j] at z
  · rw [coeff_map] at unit
    have u1 := curveO_unit (le_antisymm (curveIn_bound _) (le_of_not_gt
      (fun h => unit ((curveRed_zero _).mpr h))))
    rw [←mul_assoc] at z
    exact wide_survive pu hb top (by omega : x+j.val < 11) e (by unfold e; omega)
      ((u1.map curveMod).mul_left_eq_zero.mp z.symm)
  · intro k _ ne
    exact wide_product_zero pu hb top (by omega) (by unfold e; omega) (other k ne)
  · simp


end
end A066023.Parametric
