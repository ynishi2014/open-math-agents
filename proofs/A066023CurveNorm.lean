import A066023CurveFactors

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

theorem curve_norm_seven : ‖(7:L)‖ = (7:ℝ)⁻¹ := by
  have eq := PadicAlgCl.norm_extends 7 (7 : ℚ_[7])
  have hv := Padic.norm_p (p := 7)
  norm_num at hv
  rw [map_ofNat] at eq
  exact eq.trans (by simpa only [one_div] using hv)

theorem curve_pi_pos {u : L} (pu : IsPrimitiveRoot u 7) :
    0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (pu.ne_one (by decide)))

private theorem bound_sum {x y : L} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 :=
  (norm_add_le_max x y).trans (max_le hx hy)

private theorem bound_nat (n : ℕ) {x : L} (hx : ‖x‖ ≤ 1) : ‖(n:L)*x‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ (norm_natCast_le_one L n) (norm_nonneg _) hx

/-- The normalization at seven, directly from the translated cyclotomic equation. -/
theorem curve_pi_norm {u : L} (pu : IsPrimitiveRoot u 7) :
    ‖u-1‖^6 = (7:ℝ)⁻¹ := by
  let x := u-1
  have hu : ‖u‖ = 1 := (pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : 7 ≠ 0)).mp
    (by rw [←norm_pow,pu.pow_eq_one,norm_one,one_pow])
  have hx : ‖x‖ ≤ 1 := by
    unfold x
    rw [sub_eq_add_neg]
    exact bound_sum hu.le (by simp)
  have hp (n : ℕ) : ‖x^n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  let q := x^4 + 3*x^3 + 5*x^2 + 5*x + 3
  have hq : ‖q‖ ≤ 1 := by
    unfold q
    apply bound_sum
    · apply bound_sum
      · apply bound_sum
        · apply bound_sum (hp 4)
          simpa using bound_nat 3 (hp 3)
        · simpa using bound_nat 5 (hp 2)
      · simpa using bound_nat 5 hx
    · simpa using norm_natCast_le_one L 3
  have vanish := geometric u
  rw [pu.pow_eq_one,sub_self,mul_eq_zero] at vanish
  have poly := vanish.resolve_left (sub_ne_zero.mpr (pu.ne_one (by decide)))
  have eq : x^6 = -(7:L)*(1+x*q) := by
    dsimp [q,x]
    unfold sevenSum at poly
    linear_combination poly
  have prod : ‖x‖^6 = (7:ℝ)⁻¹ * ‖1+x*q‖ := by
    rw [←norm_pow,eq,norm_mul,norm_neg,curve_norm_seven]
  have bound : ‖x*q‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hq
  have small : ‖x‖ < 1 := by
    apply (pow_lt_one_iff_of_nonneg (norm_nonneg x) (by decide : 6 ≠ 0)).mp
    rw [prod]
    have := bound_sum (x := 1) (by simp) bound
    linarith
  have less : ‖x*q‖ < ‖(1:L)‖ := by
    rw [norm_mul,norm_one]
    exact (mul_le_of_le_one_right (norm_nonneg x) hq).trans_lt small
  rw [norm_add_eq_max_of_norm_ne_norm less.ne',max_eq_left less.le,norm_one,mul_one] at prod
  exact prod

theorem curve_pi_small {u : L} (pu : IsPrimitiveRoot u 7) :
    ‖u-1‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : 6 ≠ 0)).mp
      (by rw [curve_pi_norm pu]; norm_num)

theorem curve_pi_eq {u v : L} (pu : IsPrimitiveRoot u 7) (pv : IsPrimitiveRoot v 7) :
    ‖u-1‖ = ‖v-1‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 6 ≠ 0)).mp
    ((curve_pi_norm pu).trans (curve_pi_norm pv).symm)

theorem curve_rat_order {u : L} (pu : IsPrimitiveRoot u 7) (q : ℚ) (ne : q ≠ 0) :
    ∃ k : ℤ, ‖algebraMap ℚ L q‖ = ‖u-1‖^(6*k) := by
  have nz : (q : ℚ_[7]) ≠ 0 := by exact_mod_cast ne
  refine ⟨(q : ℚ_[7]).valuation,?_⟩
  rw [IsScalarTower.algebraMap_eq ℚ ℚ_[7] L, RingHom.comp_apply,
    PadicAlgCl.norm_extends,show algebraMap ℚ ℚ_[7] q = (q : ℚ_[7]) from rfl,Padic.norm_eq_zpow_neg_valuation nz,
    zpow_mul,show ‖u-1‖^(6:ℤ) = (7:ℝ)⁻¹ by simpa using curve_pi_norm pu]
  rw [zpow_neg,inv_zpow]; norm_num

end
end A066023.Parametric
