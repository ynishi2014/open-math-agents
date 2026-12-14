import A066023CurveDescent

namespace A066023.Parametric
open Polynomial IntermediateField
open scoped IntermediateField
noncomputable section

/-- Evaluation of a rational polynomial identity transfers from any primitive
seventh root to every other one, even over a different field. -/
theorem curve_transfer {K : Type*} [Field K] [CharZero K] {z : ℂ}
    (pr : IsPrimitiveRoot z 7) {u : K} (pu : IsPrimitiveRoot u 7)
    {P Q : ℚ[X]} (eq : aeval z P = aeval z Q) : aeval u P = aeval u Q := by
  have d : minpoly ℚ z ∣ P-Q := minpoly.dvd_iff.mpr (by rw [map_sub,eq,sub_self])
  rw [←cyclotomic_eq_minpoly_rat pr (by decide),
    cyclotomic_eq_minpoly_rat pu (by decide),minpoly.dvd_iff,map_sub] at d
  exact sub_eq_zero.mp d

private theorem point_poly {z t : ℂ} (pr : IsPrimitiveRoot z 7)
    (mem : t ∈ ℚ⟮z⟯) : ∃ A : ℚ[X], aeval z A = t := by
  have iz : IsIntegral ℚ z := (pr.isIntegral (by decide)).tower_top
  change t ∈ (ℚ⟮z⟯).toSubalgebra at mem
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic iz.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at mem
  exact mem

/-- The same two rational polynomials work for every choice of primitive
root in every characteristic-zero field. -/
theorem curve_sections {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (small : g.natDegree < 12) (sm : h.natDegree ≤ 3*g.natDegree)
    (dv : g^7-1 ∣ h^7-1) (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) :
    ∃ A B : ℚ[X], ∀ {K : Type*} [Field K] [CharZero K] (u : K),
      IsPrimitiveRoot u 7 →
      aeval (aeval u A) g = 1 ∧ aeval (aeval u A) h = u ∧
      aeval (aeval u B) g = u ∧ aeval (aeval u B) h = u^3 := by
  obtain ⟨z,pr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 7
  obtain ⟨atOne,atZ⟩ := curve_cyclotomic_points pos small sm dv bad pr
  obtain ⟨t,tk,gt,ht,_⟩ := atOne 1 (by decide) (by decide)
  obtain ⟨b,bk,gb,hb,_⟩ := atZ 3 (by decide) (by decide)
  obtain ⟨A,ha⟩ := point_poly pr tk
  obtain ⟨B,he⟩ := point_poly pr bk
  refine ⟨A,B,?_⟩
  intro K _ _ u pu
  have ga := curve_transfer pr pu (P := g.comp A) (Q := 1) (by rw [aeval_comp,ha,gt,map_one])
  have fa := curve_transfer pr pu (P := h.comp A) (Q := X) (by rw [aeval_comp,ha,ht,pow_one,aeval_X])
  have gd := curve_transfer pr pu (P := g.comp B) (Q := X) (by rw [aeval_comp,he,gb,aeval_X])
  have fd := curve_transfer pr pu (P := h.comp B) (Q := X^3) (by rw [aeval_comp,he,hb,map_pow,aeval_X])
  simp only [aeval_comp,map_pow,aeval_X,map_one] at ga fa gd fd
  exact ⟨ga,fa,gd,fd⟩

def curveCenters {K : Type*} [Field K] [CharZero K] (A : ℚ[X]) (u : K) (i : Fin 6) :=
  aeval (u^(i.val+1)) A

theorem curve_primitive_pow {K : Type*} [Field K] {u : K}
    (pu : IsPrimitiveRoot u 7) (i : Fin 6) : IsPrimitiveRoot (u^(i.val+1)) 7 :=
  pu.pow_of_coprime _ (by fin_cases i <;> decide)

theorem curve_centers_injective {K : Type*} [Field K] [CharZero K]
    {h A : ℚ[X]} {u : K} (pu : IsPrimitiveRoot u 7)
    (out : ∀ x : K, IsPrimitiveRoot x 7 → aeval (aeval x A) h = x) :
    Function.Injective (curveCenters A u) := by
  intro i j eq
  have e := congrArg (fun t => aeval t h) eq
  unfold curveCenters at e
  rw [out _ (curve_primitive_pow pu i),out _ (curve_primitive_pow pu j)] at e
  have := pu.pow_inj (by omega) (by omega) e
  exact Fin.ext (by omega)

/-- An explicit splitting over arbitrary characteristic-zero fields containing
a primitive root. The polynomial is not required to be monic. -/
theorem curve_six_split {K : Type*} [Field K] [CharZero K] {u : K} (pu : IsPrimitiveRoot u 7)
    {D h A : ℚ[X]} (deg : D.natDegree ≤ 6)
    (roots : ∀ x : K, IsPrimitiveRoot x 7 → aeval (aeval x A) D = 0)
    (out : ∀ x : K, IsPrimitiveRoot x 7 → aeval (aeval x A) h = x) :
    D.map (algebraMap ℚ K) = C (algebraMap ℚ K D.leadingCoeff) *
      ∏ i : Fin 6, (X - C (curveCenters A u i)) := by
  rw [←leadingCoeff_map_of_injective (algebraMap ℚ K).injective]
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C (curveCenters A u) _)
  · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (curve_centers_injective pu out))
    intro i
    apply dvd_iff_isRoot.mpr
    rw [IsRoot,eval_map_algebraMap]
    exact roots _ (curve_primitive_pow pu i)
  · rw [natDegree_map,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simpa using deg

end
end A066023.Parametric
