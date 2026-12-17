import A066023WideBounds

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}
variable (E : WideExpansion D i l)

theorem WideExpansion.multiple (ln : l ≠ 0) {s : CurveO} (m : curveIn s ∈ ℚ⟮u⟯)
    (e : curveRed E.a * curveRed s ^ 7 = 1) (j : Fin 6) :
    ‖curveIn (E.P.eval (j.succ.val*s)-wideTarget D.pu j.succ.val)‖ < ‖u-1‖ ∧
      (derivative (E.Q.map curveRed)).eval (j.succ.val*curveRed s) = 0 := by
  have sm : curveIn (j.succ.val*s) ∈ ℚ⟮u⟯ := by
    rw [map_mul,map_natCast]; exact mul_mem (natCast_mem _ _) m
  have sr : curveRed E.a * curveRed (j.succ.val*s) ^ 7 = (j.succ.val:CurveResidue) := by
    rw [map_mul,map_natCast,mul_pow,curve_frobenius_nat,mul_left_comm,e,mul_one]
  have hh := E.bounds ln j sm sr
  rw [map_mul,map_natCast] at hh
  exact hh

theorem WideExpansion.vanish (ln : l ≠ 0) (full : D.group ‖l‖ i = Finset.univ) :
    E.Q.map curveRed = 0 := by
  obtain ⟨s,m,e⟩ := E.inverse
  have sn : curveRed s ≠ 0 := by intro h; rw [h,zero_pow (by decide),mul_zero] at e; exact zero_ne_one e
  have sm := (natDegree_map_le (f := curveRed) (p := E.Q)).trans E.deg
  have dv := E.ordinary ln full
  let R := derivative (E.Q.map curveRed)
  have der : R = 0 := by
    by_contra nz
    let f (k : Fin 7) := k.val*curveRed s
    have inj : Function.Injective f := by
      intro a b eq
      have same : (a.val : CurveResidue) = b.val := mul_right_cancel₀ sn eq
      have equal : (a.val:F) = b.val := (algebraMap F CurveResidue).injective (by simpa using same)
      exact (by decide : ∀ a b : Fin 7, (a.val:F) = b.val → a = b) a b equal
    have le := curve_root_sum f inj R
    rw [Fin.sum_univ_succ] at le
    have lb (j : Fin 6) : 1 ≤ rootMultiplicity (f j.succ) R := by
      rw [le_rootMultiplicity_iff nz,pow_one,dvd_iff_isRoot]
      exact (E.multiple ln m e j).2
    have six : 6 ≤ ∑ a : Fin 6, rootMultiplicity (f a.succ) R :=
      le_trans (by simp) (Finset.sum_le_sum (s := Finset.univ) (fun a _ => lb a))
    have zero : 5 ≤ rootMultiplicity (f 0) R := by
      rw [le_rootMultiplicity_iff nz,show f 0 = 0 by simp [f],map_zero,sub_zero]
      apply X_pow_dvd_iff.mpr
      intro j hj
      unfold R
      rw [coeff_derivative,X_pow_dvd_iff.mp dv (j+1) (by omega),zero_mul]
    have ub : R.natDegree ≤ 10 := (natDegree_derivative_le ..).trans (by omega)
    omega
  have at0 : (E.Q.map curveRed).eval 0 = 0 := by
    rw [←coeff_zero_eq_eval_zero]; exact X_pow_dvd_iff.mp dv 0 (by decide)
  rw [wide_pure_of_derivative sm der at0,coeff_map,E.kill,map_zero,C_0,zero_mul]


end
end A066023.Parametric
