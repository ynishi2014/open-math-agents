import A066023CurveIntegerPairs

/-! A power saving for the integer pairs in any one fixed rational polynomial
parametrization. No uniformity in the coefficients is asserted. -/

namespace A066023.Parametric
open Polynomial Filter
noncomputable section

def curvePairsUpTo (g f : ℚ[X]) (N : ℕ) : Set (ℕ × ℕ) :=
  {p ∈ curveIntegerPairs g f | p.1 ≤ N}

theorem curve_pairs_up_to_finite (g f : ℚ[X]) (N : ℕ) :
    (curvePairsUpTo g f N).Finite := by
  apply ((Set.finite_Iic N).prod (Set.finite_Iic (N^3))).subset
  rintro p ⟨hp, hn⟩
  exact ⟨hn, hp.2.2.1.le.trans (Nat.pow_le_pow_left hn 3)⟩

/-- The two bounds at infinity can be used simultaneously, even when the
leading coefficient is negative. The interval between them costs a constant. -/
theorem curve_parameter_bound {g : ℚ[X]} (deg : 10 ≤ g.natDegree) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (z : ℚ) (n N : ℕ), g.eval z = n → n ≤ N → 1 ≤ N →
        |(z : ℝ)| ≤ D * (N : ℝ)^(1/10 : ℝ) := by
  have nz := ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega)
  have hd : (X^10 : ℚ[X]).degree ≤ g.degree := by
    rw [degree_X_pow, degree_eq_natDegree nz]
    exact_mod_cast deg
  obtain ⟨a, ha, big⟩ := ((X^10 : ℚ[X]).isBigO_atTop_of_degree_le g hd).exists_pos
  obtain ⟨b, hb, small⟩ := ((X^10 : ℚ[X]).isBigO_atBot_of_degree_le g hd).exists_pos
  obtain ⟨u, hu⟩ := eventually_atTop.1 big.bound
  obtain ⟨l, hl⟩ := eventually_atBot.1 small.bound
  let D := max (max a b) (max 1 (max (u : ℝ) (-(l : ℝ))))
  have d1 : 1 ≤ D := le_max_of_le_right (le_max_left _ _)
  have dp : 0 ≤ D := zero_le_one.trans d1
  refine ⟨D, d1, ?_⟩
  intro z n N eq hn hN
  have root : 1 ≤ (N : ℝ)^(1/10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  by_cases near : |(z : ℝ)| ≤ D
  · exact near.trans (le_mul_of_one_le_right dp root)
  have major : ‖(X^10 : ℚ[X]).eval z‖ ≤ D * ‖g.eval z‖ := by
    by_cases right : u ≤ z
    · exact (hu z right).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left (le_max_left _ _)) (norm_nonneg _))
    have left : z ≤ l := by
      by_contra! opposite
      apply near
      have hz : (l : ℝ) < z := by exact_mod_cast opposite
      have hz' : (z : ℝ) < u := by exact_mod_cast lt_of_not_ge right
      have h1 : (u : ℝ) ≤ D :=
        le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      have h2 : -(l : ℝ) ≤ D :=
        le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      exact abs_le.mpr ⟨by linarith, hz'.le.trans h1⟩
    exact (hl z left).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_right _ _)) (norm_nonneg _))
  rw [eval_pow, eval_X, eq, norm_pow, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at major
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  norm_num
  exact major.trans (mul_le_mul (le_self_pow₀ d1 (by decide))
      (by exact_mod_cast hn) (by positivity) (by positivity))

/-- A set of pairs parametrized by a bounded integer has at most as many
elements as the interval, with no injectivity assumption on the parameters. -/
theorem curve_lattice_count {S : Set (ℕ × ℕ)} (H : ℝ) (hH : 0 ≤ H)
    (xy : ℤ → ℚ × ℚ)
    (rep : ∀ p ∈ S, ∃ t : ℤ, |(t : ℝ)| ≤ H ∧ xy t = ((p.1 : ℚ), (p.2 : ℚ))) :
    (S.ncard : ℝ) ≤ 2 * H + 1 := by
  let I := Finset.Icc (-⌊H⌋) ⌊H⌋
  let emb (p : ℕ × ℕ) : ℚ × ℚ := (p.1, p.2)
  have inj : Function.Injective emb := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    simpa [emb] using eq
  have le : S.ncard ≤ I.card := by
    calc
      S.ncard ≤ (xy '' (I : Set ℤ)).ncard := by
        apply Set.ncard_le_ncard_of_injOn emb _ inj.injOn (I.finite_toSet.image xy)
        intro p hp
        obtain ⟨t, ht, eq⟩ := rep p hp
        have it : |t| ≤ ⌊H⌋ := Int.le_floor.mpr (by exact_mod_cast ht)
        exact ⟨t, Finset.mem_Icc.mpr (abs_le.mp it), eq⟩
      _ ≤ (I : Set ℤ).ncard := Set.ncard_image_le I.finite_toSet
      _ = I.card := Set.ncard_coe_finset I
  have fp : 0 ≤ ⌊H⌋ := Int.floor_nonneg.mpr hH
  have size : (I.card : ℤ) = ⌊H⌋ + 1 - -⌊H⌋ :=
    Int.card_Icc_of_le _ _ (by omega)
  have eqR : (I.card : ℝ) = (⌊H⌋ : ℝ) + 1 - -(⌊H⌋ : ℝ) := by exact_mod_cast size
  exact (Nat.cast_le.mpr le).trans (by rw [eqR]; linarith [Int.floor_le H])

/-- The constant depends only on the input polynomial once its degree is at
least ten. It works for all output polynomials, regardless of their degree. -/
theorem curve_count_of_degree {g : ℚ[X]} (deg : 10 ≤ g.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℚ[X]) (N : ℕ), 1 ≤ N →
      ((curvePairsUpTo g f N).ncard : ℝ) ≤ C * (N : ℝ)^(1/10 : ℝ) := by
  obtain ⟨L, lp, den⟩ := curve_fixed_denominator (g := g) (by omega)
  obtain ⟨D, d1, bound⟩ := curve_parameter_bound deg
  have dl : 0 < (L : ℝ) := by exact_mod_cast lp
  have dp : 0 < D := zero_lt_one.trans_le d1
  refine ⟨2 * L * D + 1, by positivity, ?_⟩
  intro f N hN
  let R := (N : ℝ)^(1/10 : ℝ)
  have r1 : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have rp : 0 < R := zero_lt_one.trans_le r1
  let xy (t : ℤ) := (g.eval ((t : ℚ)/L), f.eval ((t : ℚ)/L))
  refine (curve_lattice_count ((L : ℝ)*D*R) (by positivity) xy ?_).trans ?_
  · rintro p ⟨⟨_, _, _, _, z, hz, hf⟩, hn⟩
    obtain ⟨t, rfl⟩ := den z (p.1 : ℤ) (by simpa using hz)
    refine ⟨t, ?_, Prod.ext hz hf⟩
    have h := bound _ _ _ hz hn hN
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_div, abs_of_pos dl,
        div_le_iff₀ dl] at h
    exact h.trans_eq (by unfold R; ring)
  · change 2*((L : ℝ)*D*R)+1 ≤ (2*L*D+1)*R
    linarith

/-- The main bound also includes constant inputs and the case of finitely
many pairs. Each pair is counted once even if it has many parameters. -/
theorem curve_one_pole_count (g f : ℚ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((curvePairsUpTo g f N).ncard : ℝ) ≤ C * (N : ℝ)^(1/10 : ℝ) := by
  by_cases finite : (curveIntegerPairs g f).Finite
  · refine ⟨(curveIntegerPairs g f).ncard + 1, by positivity, ?_⟩
    intro N hN
    have le : (curvePairsUpTo g f N).ncard ≤ (curveIntegerPairs g f).ncard :=
      Set.ncard_le_ncard (fun _ h => h.1) finite
    have root : 1 ≤ (N : ℝ)^(1/10 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    exact (Nat.cast_le.mpr le).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) root))
  obtain ⟨C, pos, h⟩ := curve_count_of_degree (curve_one_pole_integer_pairs finite).2.2
  exact ⟨C, pos, h f⟩

theorem curve_one_pole_isBigO (g f : ℚ[X]) :
    (fun N : ℕ => ((curvePairsUpTo g f N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/10 : ℝ)) := by
  obtain ⟨C, _, h⟩ := curve_one_pole_count g f
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1/10))]
  exact h N hN

end
end A066023.Parametric
