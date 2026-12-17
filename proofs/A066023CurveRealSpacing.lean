import Mathlib

/-! Logarithmic counting for the real two-pole case, conditional on a
height bound and the separation arising from a nonzero integral norm. -/

namespace A066023.Parametric
open Filter
noncomputable section

/-- If x and y are different reciprocal-conjugate parameters, integrality
of the norm of their scaled difference gives a spacing inequality. -/
theorem curve_norm_gap {B x y : ℝ} (hB : 0 < B) (ne : x ≠ y)
    (integral : ∃ k : ℤ, B*(x-y) * (B*(x⁻¹-y⁻¹)) = k) :
    x*y ≤ (B*(x-y))^2 := by
  by_cases pos : 0 < x*y
  · obtain ⟨k, hk⟩ := integral
    have nz := mul_ne_zero_iff.mp pos.ne'
    have p : 0 < (B*(x-y))^2 := sq_pos_of_ne_zero
      (mul_ne_zero hB.ne' (sub_ne_zero.mpr ne))
    have eq : (B*(x-y))^2 = (-k : ℝ) * (x*y) := by
      rw [← hk]
      field_simp [nz.1, nz.2]
      ring
    have kp : 0 < -(k : ℝ) := pos_of_mul_pos_left (eq ▸ p) pos.le
    have neg : 0 < -k := by exact_mod_cast kp
    have one : 1 ≤ -(k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -k by omega)
    exact (le_mul_of_one_le_left pos.le one).trans_eq eq.symm
  exact (le_of_not_gt pos).trans (sq_nonneg _)

/-- Two positive values with a gap forced by a norm grow geometrically. -/
theorem curve_ratio_step {B x y : ℝ} (hB : 0 < B) (hx : 0 < x) (hxy : x ≤ y)
    (gap : x * y ≤ (B * (x-y))^2) : x * (1 + 1/B) ≤ y := by
  have le : x ≤ B * (y-x) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
      (mul_nonneg hB.le (sub_nonneg.mpr hxy))
    calc
      x^2 = x * x := sq _
      _ ≤ x * y := mul_le_mul_of_nonneg_left hxy hx.le
      _ ≤ (B * (x-y))^2 := gap
      _ = (B * (y-x))^2 := by ring
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one, add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ hB, mul_comm]
  exact le

private theorem slot_step {B H x y : ℝ} (hB : 0 < B) (hH : 1 ≤ H)
    (hx : 1 ≤ H * x) (hxy : x ≤ y) (gap : x * y ≤ (B * (x-y))^2) :
    ⌊Real.log (H*x) / Real.log (1+1/B)⌋₊ <
      ⌊Real.log (H*y) / Real.log (1+1/B)⌋₊ := by
  have hp := zero_lt_one.trans_le hH
  have xp : 0 < x := pos_of_mul_pos_right (zero_lt_one.trans_le hx) hp.le
  have hr : 1 < 1+1/B := by simp [hB]
  have logp := Real.log_pos hr
  have step : Real.log (H*x) / Real.log (1+1/B) + 1 ≤
      Real.log (H*y) / Real.log (1+1/B) := by
    apply (le_div_iff₀ logp).mpr
    rw [add_mul, div_mul_cancel₀ _ logp.ne', one_mul,
      ← Real.log_mul (by positivity) (by positivity), mul_assoc]
    exact Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (curve_ratio_step hB xp hxy gap) hp.le)
  have le := Nat.floor_mono step
  rw [Nat.floor_add_one (div_nonneg (Real.log_nonneg hx) logp.le)] at le
  exact le

/-- A signed collection in [1/H,H] in absolute value. For reciprocal real
conjugates and integral Bv the norm of B(v-w) supplies the gap hypothesis. -/
theorem curve_signed_spacing {α : Type*} {S : Set α} {B H : ℝ}
    (hB : 0 < B) (hH : 1 ≤ H) (v : α → ℝ)
    (bounds : ∀ x ∈ S, 1 ≤ H * |v x| ∧ |v x| ≤ H)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → v x * v y ≤ (B*(v x-v y))^2) :
    S.Finite ∧ (S.ncard : ℝ) ≤ 4 * Real.log H / Real.log (1+1/B) + 2 := by
  let rate := Real.log (1+1/B)
  have rp : 0 < rate := Real.log_pos (by simp [hB])
  have hp := zero_lt_one.trans_le hH
  let top := Real.log (H*H) / rate
  let box := Set.Iic (1 : ℕ) ×ˢ Set.Iic ⌊top⌋₊
  have fin : box.Finite := (Set.finite_Iic _).prod (Set.finite_Iic _)
  let code (x : α) : ℕ × ℕ :=
    (if 0 ≤ v x then 1 else 0, ⌊Real.log (H * |v x|) / rate⌋₊)
  have maps : Set.MapsTo code S box := by
    intro x hx
    obtain ⟨lo, hi⟩ := bounds x hx
    refine ⟨?_, Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le lo)
        (mul_le_mul_of_nonneg_left hi hp.le)) rp.le)⟩
    change (if 0 ≤ v x then 1 else 0 : ℕ) ≤ 1
    split <;> decide
  have inj : Set.InjOn code S := by
    intro x hx y hy eq
    by_contra ne
    have sign : (if 0 ≤ v x then 1 else 0 : ℕ) = (if 0 ≤ v y then 1 else 0 : ℕ) :=
      congrArg Prod.fst eq
    have same : ⌊Real.log (H*|v x|) / rate⌋₊ = ⌊Real.log (H*|v y|) / rate⌋₊ :=
      congrArg Prod.snd eq
    have sep : |v x| * |v y| ≤ (B * (|v x| - |v y|))^2 := by
      have h := gap x hx y hy ne
      by_cases a : 0 ≤ v x <;> by_cases b : 0 ≤ v y
      · rwa [abs_of_nonneg a, abs_of_nonneg b]
      · simp [a,b] at sign
      · simp [a,b] at sign
      · rw [abs_of_neg (lt_of_not_ge a), abs_of_neg (lt_of_not_ge b), neg_mul_neg]
        exact h.trans_eq (by ring)
    rcases le_total |v x| |v y| with h|h
    · exact (slot_step hB hH (bounds x hx).1 h sep).ne same
    · have rev : |v y| * |v x| ≤ (B * (|v y| - |v x|))^2 := by
        rw [mul_comm |v y|]
        exact sep.trans_eq (by ring)
      exact (slot_step hB hH (bounds y hy).1 h rev).ne same.symm
  refine ⟨Set.Finite.of_injOn maps inj fin, ?_⟩
  have le := Set.ncard_le_ncard_of_injOn code maps inj fin
  unfold box at le
  rw [Set.ncard_prod, Set.ncard_Iic_nat, Set.ncard_Iic_nat] at le
  have l : (S.ncard : ℝ) ≤ (1+1)*((⌊top⌋₊ : ℝ)+1) := by exact_mod_cast le
  have lp : 0 ≤ top :=
    div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hH hH)) rp.le
  have ub := l.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.floor_le lp) 1) (by norm_num : (0 : ℝ) ≤ 1+1))
  apply ub.trans_eq
  unfold top rate
  rw [Real.log_mul hp.ne' hp.ne']
  ring

/-- Once a parameter and its inverse have size at most A*N, the integral
norm condition suffices for logarithmic growth. Multiplicities of the
parameter are excluded by the injectivity hypothesis. -/
theorem curve_two_pole_log {α : Type*} (S : ℕ → Set α) (v : α → ℝ)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B)
    (inj : ∀ N : ℕ, 1 ≤ N → Set.InjOn v (S N))
    (bounds : ∀ N : ℕ, 1 ≤ N → ∀ x ∈ S N, 1 ≤ A*N*|v x| ∧ |v x| ≤ A*N)
    (integral : ∀ N : ℕ, 1 ≤ N → ∀ x ∈ S N, ∀ y ∈ S N, ∃ k : ℤ,
      B*(v x-v y) * (B*((v x)⁻¹-(v y)⁻¹)) = k) :
    (∀ N : ℕ, 1 ≤ N → (S N).Finite) ∧
    (fun N : ℕ => ((S N).ncard : ℝ)) =O[atTop] (fun N : ℕ => Real.log N) := by
  let r := Real.log (1+1/B)
  have rp : 0 < r := Real.log_pos (by simp [hB])
  have estimate (N : ℕ) (hN : 1 ≤ N) : (S N).Finite ∧
      ((S N).ncard : ℝ) ≤ 4 * Real.log (A*N) / r + 2 := by
    apply curve_signed_spacing hB
      (one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hN : (1 : ℝ) ≤ N)) v (bounds N hN)
    intro x hx y hy ne
    exact curve_norm_gap hB (mt (inj N hN hx hy) ne) (integral N hN x hx y hy)
  refine ⟨fun N hN => (estimate N hN).1,
    Asymptotics.IsBigO.of_bound (4 * (Real.log A+1) / r + 2) ?_⟩
  have high : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 1, high] with N hN hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hn)]
  refine (estimate N hN).2.trans ?_
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.log_mul (zero_lt_one.trans_le hA).ne' hp.ne']
  have lb := le_mul_of_one_le_right (Real.log_nonneg hA) hn
  calc
    _ ≤ 4 * ((Real.log A + 1) * Real.log N) / r + 2 * Real.log N := by
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ rp.le
        linarith
      · linarith
    _ = _ := by ring

theorem curve_log_to_tenth {h : ℕ → ℝ}
    (log : h =O[atTop] (fun N : ℕ => Real.log N)) :
    h =O[atTop] (fun N : ℕ => (N : ℝ)^(1/10 : ℝ)) :=
  log.trans ((isLittleO_log_rpow_atTop (r := 1/10) (by norm_num)).isBigO.comp_tendsto
    tendsto_natCast_atTop_atTop)

end
end A066023.Parametric
