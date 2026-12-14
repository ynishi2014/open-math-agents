import A066023OutputIntegral

/-! Matching the top two layers in weight (1,2). All sums are finite.
The lower layers are bounded independently of the input degree. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

def WeightLE (P : Bi) (w : ℕ) : Prop :=
  ∀ j ∈ P.support, ∀ i ∈ (P.coeff j).support, i + 2*j ≤ w

def layer (P : Bi) (w : ℕ) (y : ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ P.support, ∑ i ∈ (P.coeff j).support,
    if i + 2*j + l = w then ((P.coeff j).coeff i : ℝ) * y^j else 0

def remainder (P : Bi) (w : ℕ) (y z : ℝ) : ℝ :=
  ∑ l ∈ range (w+1), layer P w y (2+l) * z^l

theorem layer_bound (P : Bi) (w l : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    |layer P w y l| ≤ ((P.natDegree : ℝ)+1) * height P := by
  have hs : P.support.card ≤ P.natDegree + 1 := by
    rw [← card_range (P.natDegree + 1)]
    exact card_le_card (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj)))
  unfold layer
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ P.support, (height P : ℝ) := by
      apply sum_le_sum
      intro j _
      rw [sum_eq_single (w - (2*j+l))]
      · split_ifs
        · rw [abs_mul, abs_pow]
          apply le_trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hy) (abs_nonneg _))
          rw [mul_one, ← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast coeff_le_height P _ j
        · simp
      · intro i _ hi
        rw [if_neg (by omega)]
      · intro hi
        rw [notMem_support_iff.mp hi]
        simp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast hs

theorem scaled_layers {P : Bi} {w n : ℕ} {t : ℤ} {z y : ℝ}
    (hw : WeightLE P w) (hz : (n : ℝ)*z = 1) (hy : y = t*z^2) :
    value P n t * z^w = layer P w y 0 + z * layer P w y 1 + z^2 * remainder P w y z := by
  have hs : (∑ l ∈ range (2+(w+1)), layer P w y l * z^l) = value P n t * z^w := by
    unfold layer value
    rw [eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm, coe_evalRingHom, eval_eq_sum, Polynomial.sum_def]
    push_cast
    simp only [sum_mul]
    apply sum_congr rfl
    intro i hi
    have he := hw j hj i hi
    rw [sum_eq_single_of_mem (w-(i+2*j)) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega), hy, mul_pow, ← pow_mul, ← Nat.sub_add_cancel he,
        show w - (i + 2*j) + (i+2*j) - (i+2*j) = w-(i+2*j) by omega,
        pow_add z _ (i+2*j), pow_add z i]
      have hi' : (n:ℝ)^i * z^i = 1 := by rw [← mul_pow, hz, one_pow]
      linear_combination -(((P.coeff j).coeff i : ℝ) * (t:ℝ)^j * z^(2*j) *
        z^(w-(i+2*j))) * hi'
    · intro l _ hl
      rw [if_neg (by omega), zero_mul]
  rw [← hs, sum_range_add, sum_range_succ, sum_range_one]
  simp only [pow_zero, pow_one, mul_one, pow_add, remainder, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro l _
    ring

theorem remainder_bound (P : Bi) (w : ℕ) {y z : ℝ} (hy : |y| ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    |remainder P w y z| ≤ 2 * (((P.natDegree:ℝ)+1) * height P) := by
  let B := ((P.natDegree:ℝ)+1) * height P
  have hg : (∑ i ∈ range (w+1), z^i) ≤ 2 := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := w+1) hz (by linarith)
    rw [Nat.Ico_zero_eq_range, pow_zero] at h
    exact h.trans ((div_le_iff₀ (by linarith : 0 < 1 - z)).mpr (by linarith))
  unfold remainder
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range (w+1), z^i * B := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_pow, abs_of_nonneg hz, mul_comm]
      exact mul_le_mul_of_nonneg_left (layer_bound P _ _ hy) (by positivity)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hg (by positivity)

theorem remainder_mass (P : Bi) (w : ℕ) {y z : ℝ} (hy : |y| ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) : |remainder P w y z| ≤ (mass P : ℝ) := by
  unfold remainder layer mass
  push_cast
  simp only [sum_mul]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem (w-(i+2*j+2)) (mem_range.mpr (by omega))]
  · split_ifs
    · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hz]
      apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz hz'))
      apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hy))
      simp
    · simp
  · intro l _ hl
    rw [if_neg (by omega), zero_mul]

theorem two_layers {z a₀ a₁ g₀ g₁ g q₀ q₁ q M : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (hg : g₀ + z*g₁ + z^2*g = 0)
    (hm : |g₁| ≤ M) (ht : |g| ≤ 2*M) (h₀ : q₀ = g₀*a₀) (h₁ : q₁ = g₁*a₀ + g₀*a₁) :
    |q₀ + z*q₁ + z^2*q| ≤ z^2 * (|q| + 2*M*(|a₀| + |a₁|)) := by
  have he : q₀ + z*q₁ + z^2*q = z^2 * (q - (g*a₀ + (g₁ + z*g)*a₁)) := by
    rw [h₀, h₁]
    linear_combination (a₀ + z*a₁)*hg
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg z)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (abs_sub _ _).trans
  apply add_le_add_right
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hz]
  nlinarith [abs_nonneg g]

theorem candidate_scale {n : ℕ} {t : ℤ} (hc : Candidate n t) :
    (n : ℝ) * (n : ℝ)⁻¹ = 1 ∧ 0 < (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1/2 ∧
    |(t:ℝ) * (n : ℝ)⁻¹ ^ 2| ≤ 1 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast hc.1
  have hp : (0:ℝ) < n := by linarith
  have ht : (1:ℝ) < t := by exact_mod_cast hc.2.1
  have hu : (t:ℝ) ≤ (n:ℝ)^2 - n := by exact_mod_cast hc.2.2.1
  refine ⟨mul_inv_cancel₀ hp.ne', by positivity, ?_, ?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn
  · rw [abs_of_nonneg (by positivity), inv_pow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr (by linarith)

theorem quotient_scale {n b : ℕ} {z : ℝ} {c : ℤ} (hn : 2 ≤ n)
    (hz : (n:ℝ)*z = 1) :
    |(c:ℝ)| ≤ 2^b * |((mark n 7 ^ b * c : ℤ):ℝ) * z^(6*b)| := by
  have hb : (n:ℝ)^6 ≤ 2 * (mark n 7:ℝ) := by exact_mod_cast mark_lower hn
  have h1 : 1 ≤ 2 * (mark n 7:ℝ) * z^6 := by
    have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ z^6 by positivity)
    rwa [← mul_pow, hz, one_pow] at h
  have hc := mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n := b)) (abs_nonneg (c:ℝ))
  rw [one_mul] at hc
  apply hc.trans
  push_cast
  rw [mul_pow, mul_pow, pow_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have hf : 0 ≤ (mark n 7:ℝ) := by nlinarith [show 0 ≤ (n:ℝ)^6 by positivity]
  rw [abs_of_nonneg hf, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ z^6)]
  exact le_of_eq (by ring)

/-- The numerical part of (5) with H controlling every coefficient.
Only agreement at the specified y of the first two layers is required. -/
theorem quotient_bound {n b w : ℕ} {t c : ℤ} {P Q : Bi} {a₀ a₁ : ℝ}
    (hc : Candidate n t) (hw : WeightLE P w) (hv : value P n t = 0)
    (hq : WeightLE Q (6*b+2)) (he : value Q n t = mark n 7 ^ b * c)
    (hmatch : let y := (t:ℝ) * (n:ℝ)⁻¹ ^ 2
              layer Q (6*b+2) y 0 = layer P w y 0 * a₀ ∧
              layer Q (6*b+2) y 1 = layer P w y 1 * a₀ + layer P w y 0 * a₁) :
    |(c:ℝ)| ≤ 2^b * ((mass Q:ℝ) + 2 * (((P.natDegree:ℝ)+1) * height P) *
      (|a₀| + |a₁|)) := by
  let z := (n:ℝ)⁻¹
  let y := (t:ℝ)*z^2
  obtain ⟨hz,hp,hu,hy⟩ := candidate_scale hc
  obtain ⟨h₀,h₁⟩ := hmatch
  have hg := scaled_layers (t := t) (y := y) hw hz rfl
  rw [hv, Int.cast_zero, zero_mul] at hg
  have hs := two_layers (q := remainder Q (6*b+2) y z) hp.le hu hg.symm
    (layer_bound P w 1 hy) (remainder_bound P w hy hp.le hu) h₀ h₁
  rw [← scaled_layers hq hz rfl, he, pow_add, ← mul_assoc, abs_mul, abs_of_nonneg
    (sq_nonneg ((n:ℝ)⁻¹)), mul_comm _ ((n:ℝ)⁻¹ ^ 2)] at hs
  apply (quotient_scale hc.1 hz).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_of_mul_le_mul_left hs (by positivity)).trans
    (add_le_add_left (remainder_mass Q _ hy hp.le (by linarith)) _)

end A066023.OutputDegree
