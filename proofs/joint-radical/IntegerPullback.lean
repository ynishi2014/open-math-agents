import CandidateImage

/-! Clear denominators after Y ↦ (X+1)T−1, and prove that a nonzero
polynomial stays nonzero by evaluating away from X = −1. -/
noncomputable section
namespace A066023.Joint
open A066023.OutputDegree Polynomial

def rationalValue (x t : ℚ) : Bi →+* ℚ :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom ℚ) x) t

theorem cast_value (G : Bi) (n : ℕ) (t : ℤ) :
    (value G n t : ℚ) = rationalValue n t G := by
  let c := Int.castRingHom ℚ
  have he : c.comp (evalRingHom (n : ℤ)) = eval₂RingHom c (n : ℚ) := by
    ext <;> simp [c]
  change c (G.eval₂ (evalRingHom (n : ℤ)) t) = _
  rw [hom_eval₂, he]
  rfl

def shifted (x t : ℚ) : Fin 2 → ℚ := ![x, (x+1)*t - 1]

/-- A single common denominator works identically in both variables. -/
theorem clear_denominators (P : Poly) :
    ∃ (G : Bi) (d : ℤ), d ≠ 0 ∧ ∀ x t : ℚ,
      rationalValue x t G = d * MvPolynomial.aeval (shifted x t) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (C a.num), a.den, by exact_mod_cast a.den_ne_zero, ?_⟩
    intro x t
    simp only [rationalValue, coe_eval₂RingHom, eval₂_C,
      MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, Int.cast_natCast]
    exact (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den : ℚ) ≠ 0)).mp
      a.num_div_den |>.trans (mul_comm _ _)
  | add p q hp hq =>
    obtain ⟨G, d, hd, hg⟩ := hp
    obtain ⟨H, e, he, hh⟩ := hq
    refine ⟨e * G + d * H, d * e, mul_ne_zero hd he, ?_⟩
    intro x t
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast, hg, hh, Int.cast_mul, map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨G, d, hd, hg⟩ := hp
    let U : Fin 2 → Bi := ![C X, (C X + 1) * X - 1]
    refine ⟨G * U i, d, hd, ?_⟩
    intro x t
    have he : rationalValue x t (U i) = shifted x t i := by
      fin_cases i <;> simp [U, shifted, rationalValue]
    rw [map_mul, hg, he, map_mul, MvPolynomial.aeval_X, mul_assoc]

theorem shifted_injective {P : Poly}
    (h : ∀ x t : ℚ, MvPolynomial.aeval (shifted x t) P = 0) : P = 0 := by
  apply MvPolynomial.funext_set (fun _ => ({-1} : Set ℚ)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro z hz
  have hn : z 0 ≠ -1 := hz 0 (Set.mem_univ _)
  have he : shifted (z 0) ((z 1 + 1) / (z 0 + 1)) = z := by
    funext i
    fin_cases i
    · rfl
    · change (z 0 + 1) * ((z 1 + 1) / (z 0 + 1)) - 1 = z 1
      rw [mul_div_cancel₀ _ (by intro h0; apply hn; linarith), add_sub_cancel_right]
  rw [map_zero, ← MvPolynomial.aeval_eq_eval]
  exact he ▸ h _ _

theorem candidate_polynomial (h : OnCurve) :
    ∃ G : Bi, G ≠ 0 ∧ ∀ n t, Candidate n t → value G n t = 0 := by
  obtain ⟨P, hP, hsol⟩ := h
  obtain ⟨G, d, hd, hg⟩ := clear_denominators P
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  refine ⟨G, ?_, ?_⟩
  · intro he
    apply hP
    apply shifted_injective
    intro x t
    exact (mul_eq_zero.mp ((hg x t).symm.trans (by rw [he, map_zero]))).resolve_left hd'
  · intro n t hc
    obtain ⟨m, hm, he⟩ := candidate_image hc
    have hx : shifted n t = coords n m := by
      have hy := congrArg (Int.castRingHom ℚ) he
      change (↑(↑m : ℤ) : ℚ) = ↑(((n : ℤ)+1)*t - 1) at hy
      push_cast at hy
      simp [coords, shifted, hy]
    apply (Int.cast_eq_zero (α := ℚ)).mp
    rw [cast_value, hg, hx, hsol n m hm, mul_zero]

end A066023.Joint
