import A066023CurvePowerCount

namespace A066023.Parametric
open Polynomial Filter
noncomputable section

def DegreeElevenClassification : Prop :=
  ∀ G H : ℚ[X], G.natDegree = 11 → H.natDegree ≤ 33 → G^7-1 ∣ H^7-1 →
    H = 1 ∨ H = G ∨ H = G^2 ∨ H = G^3

theorem twelve_of_eleven (ten : DegreeTenClassification) (eleven : DegreeElevenClassification) :
    DegreeFloor 12 := by
  intro g f pts
  obtain ⟨⟨u,eq⟩,sm,_⟩ := curve_one_pole_integer_pairs pts
  have lo := eleven_of_ten ten g f pts
  by_contra! small
  obtain ⟨p,one,rise,below,_,z,hg,hf⟩ := pts.nonempty
  obtain ⟨_,dv,bad⟩ := curve_one_pole_obstruction (g := g) (z := z) (by omega) sm eq
    (by rw [hg]; exact_mod_cast one) (by rw [hg,hf]; exact_mod_cast rise)
    (by rw [hg,hf]; exact_mod_cast below)
  exact bad (eleven (-g) (-f) (by rw [natDegree_neg]; omega)
    (by rw [natDegree_neg]; omega) dv)

theorem curve_twelfth_of_cover (ten : DegreeTenClassification)
    (eleven : DegreeElevenClassification) (cover : PoleCover curveIntermediate) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) := by
  have bound := (power_of_pole_cover (by decide : 0 < 12) (twelve_of_eleven ten eleven) cover).2
  refine ⟨bound, (Asymptotics.IsBigO.of_norm_le ?_).trans bound⟩
  intro N
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (curve_exception_card_le N)

/-- The degree-ten and degree-eleven classifications, a fixed locus, and its geometric decomposition. -/
theorem curve_twelfth_of_fixed_locus (ten : DegreeTenClassification)
    (eleven : DegreeElevenClassification)
    (onCurve : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ n m : ℕ,
      (1 < n ∧ n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1) →
      MvPolynomial.aeval ![(n : ℚ), (m : ℚ)] Q = 0)
    (decompose : ∀ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 →
      PoleCover {p ∈ curveIntermediate | MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)] Q = 0}) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ))) := by
  obtain ⟨Q,nz,h⟩ := onCurve
  obtain ⟨J,fin,parts,sub⟩ := decompose Q nz
  exact curve_twelfth_of_cover ten eleven ⟨J,fin,parts,fun p hp => sub ⟨hp,h p.1 p.2 hp⟩⟩

end
end A066023.Parametric
