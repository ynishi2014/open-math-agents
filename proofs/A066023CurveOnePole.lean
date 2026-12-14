import A066023CurveNine

namespace A066023.Parametric
open Polynomial
noncomputable section

/-- All positive input degrees used by the one-pole count. -/
theorem classify_unity_through_nine {G H : ℚ[X]} (pos : 0 < G.natDegree)
    (deg : G.natDegree ≤ 9) (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 := by
  by_cases nine : G.natDegree = 9
  · exact classification_degree_nine nine sm dv
  by_cases eight : G.natDegree = 8
  · exact classification_degree_eight eight sm dv
  by_cases seven : G.natDegree = 7
  · exact classification_degree_seven seven sm dv
  by_cases six : G.natDegree = 6
  · exact classification_degree_six six sm dv
  exact classify_unity_small_input pos (by omega) sm dv

/-- The one-pole argument supplies exactly this obstruction after bounding
the output degree. A single open-interval value suffices. -/
theorem curve_one_pole_obstruction {g f h : ℚ[X]} {z : ℚ} (pos : 0 < g.natDegree)
    (sm : f.natDegree ≤ 3*g.natDegree) (eq : f^7+1 = (g^7+1)*h)
    (one : 1 < g.eval z) (rise : g.eval z < f.eval z) (below : f.eval z < (g.eval z)^3) :
    10 ≤ g.natDegree ∧ (-g)^7-1 ∣ (-f)^7-1 ∧
      ¬ ((-f)=1 ∨ (-f)=(-g) ∨ (-f)=(-g)^2 ∨ (-f)=(-g)^3) := by
  have dv : (-g)^7-1 ∣ (-f)^7-1 := ⟨h,by linear_combination -eq⟩
  have bad : ¬ ((-f)=1 ∨ (-f)=(-g) ∨ (-f)=(-g)^2 ∨ (-f)=(-g)^3) := by
    rintro (e|e|e|e)
    all_goals
      have he := congrArg (eval z) e
      simp only [eval_neg,eval_one,eval_pow] at he
      nlinarith [sq_nonneg (g.eval z)]
  refine ⟨?_,dv,bad⟩
  by_contra! low
  exact bad (classify_unity_through_nine (by simpa using pos) (by rw [natDegree_neg]; omega)
    (by simpa using sm) dv)

theorem curve_one_pole_degree {g f h : ℚ[X]} {z : ℚ} (pos : 0 < g.natDegree)
    (sm : f.natDegree ≤ 3*g.natDegree) (eq : f^7+1 = (g^7+1)*h)
    (one : 1 < g.eval z) (rise : g.eval z < f.eval z) (below : f.eval z < (g.eval z)^3) :
    10 ≤ g.natDegree :=
  (curve_one_pole_obstruction pos sm eq one rise below).1

open Filter in
/-- On an unbounded set of admissible parameters the degree condition for
classification follows from the growth of the quotient on both tails. -/
theorem curve_one_pole_unbounded {g f h : ℚ[X]} (pos : 0 < g.natDegree)
    (eq : f^7+1 = (g^7+1)*h)
    (pts : ∀ B : ℚ, ∃ z : ℚ, B < |z| ∧ 1 < g.eval z ∧ g.eval z < f.eval z ∧
      f.eval z < (g.eval z)^3) :
    f.natDegree ≤ 3*g.natDegree ∧ 10 ≤ g.natDegree := by
  have sm : f.natDegree ≤ 3*g.natDegree := by
    by_contra! big
    have nz : g^3 ≠ 0 := pow_ne_zero _ (ne_zero_of_natDegree_gt pos)
    have dg : (g^3).degree < f.degree := degree_lt_degree (by rw [natDegree_pow]; exact big)
    obtain ⟨u, hu⟩ := eventually_atTop.1
      ((f.abs_div_tendsto_atTop_atTop_of_degree_gt (g^3) dg nz).eventually (eventually_ge_atTop 1))
    obtain ⟨l, hl⟩ := eventually_atBot.1
      ((f.abs_div_tendsto_atBot_atTop_of_degree_gt (g^3) dg nz).eventually (eventually_ge_atTop 1))
    obtain ⟨z, far, one, rise, below⟩ := pts (max u (-l))
    have large : 1 ≤ |f.eval z / (g^3).eval z| := by
      by_cases high : u ≤ z
      · exact hu z high
      · apply hl
        by_contra! low
        exact far.not_ge (abs_le.mpr ⟨by linarith [le_max_right u (-l)],
          (le_of_not_ge high).trans (le_max_left _ _)⟩)
    have fp : 0 < f.eval z := zero_lt_one.trans (one.trans rise)
    have gp : 0 < (g.eval z)^3 := pow_pos (zero_lt_one.trans one) _
    rw [eval_pow, abs_of_pos (div_pos fp gp)] at large
    exact (div_lt_one gp |>.2 below).not_ge large
  obtain ⟨z, _, one, rise, below⟩ := pts 0
  exact ⟨sm, curve_one_pole_degree pos sm eq one rise below⟩

/-- The fixed denominator from the rational root argument puts the
admissible parameters in a discrete set. Both signs of the numerator count. -/
theorem curve_one_pole_infinite_params {g f h : ℚ[X]} {L : ℤ} (pos : 0 < g.natDegree)
    (eq : f^7+1 = (g^7+1)*h) (den : 0 < L)
    (pts : {t : ℤ | let z := (t : ℚ) / L; 1 < g.eval z ∧ g.eval z < f.eval z ∧
      f.eval z < (g.eval z)^3}.Infinite) :
    10 ≤ g.natDegree := by
  refine (curve_one_pole_unbounded pos eq ?_).2
  intro B
  obtain ⟨k, hk⟩ := exists_int_gt (B * L)
  obtain ⟨t, ht, out⟩ := pts.exists_notMem_finite (Set.finite_Icc (-k) k)
  refine ⟨(t : ℚ) / L, ?_, ht⟩
  have dl : 0 < (L : ℚ) := by exact_mod_cast den
  rw [abs_div, abs_of_pos dl, lt_div_iff₀ dl]
  have far : k < |t| := lt_of_not_ge fun e => out (Set.mem_Icc.mpr (abs_le.mp e))
  exact hk.trans (by exact_mod_cast far)

private theorem curve_bounded_eval (g : ℚ[X]) (B : ℚ) :
    ∃ M : ℚ, ∀ z : ℚ, |z| ≤ B → |g.eval z| ≤ M := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a+b, fun z hz => ?_⟩
    rw [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (ha z hz) (hb z hz))
  | monomial i c =>
    refine ⟨|c| * B^i, fun z hz => ?_⟩
    rw [eval_monomial, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz i) (abs_nonneg c)

/-- Infinitely many distinct positive integral inputs also suffice, with no
denominator restriction on the parameter and no degree assumptions. -/
theorem curve_one_pole_infinite_inputs {g f h : ℚ[X]} (eq : f^7+1 = (g^7+1)*h)
    (pts : {n : ℕ | 1 < n ∧ ∃ z : ℚ, g.eval z = n ∧ g.eval z < f.eval z ∧
      f.eval z < (g.eval z)^3}.Infinite) :
    f.natDegree ≤ 3*g.natDegree ∧ 10 ≤ g.natDegree := by
  have large (M : ℚ) : ∃ z : ℚ, M < g.eval z ∧ 1 < g.eval z ∧
      g.eval z < f.eval z ∧ f.eval z < (g.eval z)^3 := by
    obtain ⟨k, hk⟩ := exists_nat_gt M
    obtain ⟨n, ⟨one, z, atz, rise, below⟩, hn⟩ := pts.exists_gt k
    refine ⟨z, ?_, ?_, rise, below⟩
    · rw [atz]
      exact hk.trans (by exact_mod_cast hn)
    · rw [atz]
      exact_mod_cast one
  have pos : 0 < g.natDegree := by
    by_contra! nonpos
    obtain ⟨z, hz, _⟩ := large (g.coeff 0)
    have c := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero nonpos)
    exact hz.ne (by simpa only [eval_C] using (congrArg (eval z) c).symm)
  refine curve_one_pole_unbounded pos eq ?_
  intro B
  obtain ⟨M, bound⟩ := curve_bounded_eval g B
  obtain ⟨z, hz, good⟩ := large M
  exact ⟨z, lt_of_not_ge fun small => hz.not_ge ((le_abs_self _).trans (bound z small)), good⟩

end
end A066023.Parametric
