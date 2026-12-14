import A066023CurveSix

namespace A066023.Parametric
open Polynomial IntermediateField
open scoped IntermediateField
noncomputable section

theorem curve_min_degree {x : ℂ} (ix : IsIntegral ℚ x)
    {h : ℚ[X]} (pr : IsPrimitiveRoot (aeval x h) 7) :
    6 ≤ (minpoly ℚ x).natDegree := by
  let K := ℚ⟮x⟯
  let t : K := IntermediateField.AdjoinSimple.gen ℚ x
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ix
  let y : K := aeval t h
  have embed : K.val y = aeval x h := (aeval_algHom_apply K.val t h).symm
  have mp := minpoly.algHom_eq K.val Subtype.val_injective y
  rw [embed,←cyclotomic_eq_minpoly_rat pr (by decide)] at mp
  have ub := (congrArg natDegree mp).le.trans (minpoly.natDegree_le (A := ℚ) y)
  rw [natDegree_cyclotomic,show (7:ℕ).totient = 6 by decide] at ub
  exact ub.trans (IntermediateField.adjoin.finrank ix).le

private theorem curve_extra_dvd {g h J : ℚ[X]} (dv : g^7-1 ∣ h^7-1)
    (nz : J ≠ 0) (small : J.natDegree < 6) (d : J ∣ g-1) : J ∣ h-1 := by
  have base : g-1 ∣ g^7-1 := ⟨sevenSum g,(geometric g).symm⟩
  have prod : J ∣ (h-1)*sevenSum h := by rw [geometric]; exact d.trans (base.trans dv)
  apply IsCoprime.dvd_of_dvd_mul_right _ prod
  apply coprime_of_disjoint_complex_roots
  intro x root eq
  have it := (show IsAlgebraic ℚ x from ⟨J,nz,root⟩).isIntegral
  have vanish : sevenSum (aeval x h) = 0 := by simpa [sevenSum] using eq
  have pow := geometric (aeval x h)
  rw [vanish,mul_zero] at pow
  have pr := primitive_seven (sub_eq_zero.mp pow.symm) (by
    intro one; rw [one] at vanish; norm_num [sevenSum] at vanish)
  exact small.not_ge ((curve_min_degree it pr).trans
    (natDegree_le_of_dvd (minpoly.dvd ℚ x root) nz))

/-- Over ℚ the nontrivial outputs at the ordinary fiber use a single
irreducible sextic. The remaining factor divides H-1 with multiplicities. -/
theorem curve_residual_factor {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (small : g.natDegree < 12) (sm : h.natDegree ≤ 3*g.natDegree)
    (dv : g^7-1 ∣ h^7-1) (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) :
    ∃ D J A : ℚ[X], D.Monic ∧ Irreducible D ∧ D.natDegree = 6 ∧
      g-1 = D*J ∧ J ≠ 0 ∧ J.natDegree + 6 = g.natDegree ∧ J ∣ h-1 ∧
      ∀ {K : Type*} [Field K] [CharZero K] (u : K), IsPrimitiveRoot u 7 →
        aeval (aeval u A) D = 0 ∧ aeval (aeval u A) h = u ∧
        D.map (algebraMap ℚ K) = ∏ i : Fin 6, (X-C (curveCenters A u i)) := by
  obtain ⟨A,_,sec⟩ := curve_sections pos small sm dv bad
  obtain ⟨z,pr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 7
  let x := aeval z A
  have hx : aeval x h = z := (sec z pr).2.1
  have iz : IsIntegral ℚ z := (pr.isIntegral (by decide)).tower_top
  let E := ℚ⟮z⟯
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional iz
  let w : E := IntermediateField.AdjoinSimple.gen ℚ z
  let t := aeval w A
  have embed : E.val t = x := (aeval_algHom_apply E.val w A).symm
  have gx : aeval x (g-1) = 0 := by rw [map_sub,(sec z pr).1,map_one,sub_self]
  have dg : (g-1).natDegree = g.natDegree := by rw [←C_1,natDegree_sub_C]
  have ng : g-1 ≠ 0 := by intro e; rw [e,natDegree_zero] at dg; omega
  have ix := (show IsAlgebraic ℚ x from ⟨g-1,ng,gx⟩).isIntegral
  have lb := curve_min_degree ix (h := h) (hx.symm ▸ pr)
  have mp := minpoly.algHom_eq E.val Subtype.val_injective t
  rw [embed] at mp
  have ub := (congrArg natDegree mp).le.trans (minpoly.natDegree_le (A := ℚ) t)
  have rank : Module.finrank ℚ E = 6 := by
    rw [IntermediateField.adjoin.finrank iz,←cyclotomic_eq_minpoly_rat pr (by decide),
      natDegree_cyclotomic]; decide
  let D := minpoly ℚ x
  have dd : D.natDegree = 6 := le_antisymm (ub.trans rank.le) lb
  have mon : D.Monic := minpoly.monic ix
  obtain ⟨J,e⟩ := (show D ∣ g-1 from minpoly.dvd ℚ x gx)
  have nj : J ≠ 0 := by intro zero; rw [zero,mul_zero] at e; exact ng e
  have dj := dg
  rw [e,natDegree_mul mon.ne_zero nj,dd,add_comm] at dj
  refine ⟨D,J,A,mon,minpoly.irreducible ix,dd,e,nj,dj,
    curve_extra_dvd dv nj (by omega) ⟨D,by rw [mul_comm]; exact e⟩,?_⟩
  intro K _ _ u pu
  have roots (v : K) (pv : IsPrimitiveRoot v 7) : aeval (aeval v A) D = 0 := by
    have eq := curve_transfer pr pv (P := D.comp A) (Q := 0) (by
      rw [aeval_comp,map_zero]; exact minpoly.aeval ℚ x)
    rwa [aeval_comp,map_zero] at eq
  have out (v : K) (pv : IsPrimitiveRoot v 7) : aeval (aeval v A) h = v := by
    have eq := curve_transfer pr pv (P := h.comp A) (Q := X) (by rw [aeval_comp,aeval_X]; exact hx)
    rwa [aeval_comp,aeval_X] at eq
  refine ⟨roots _ pu,out _ pu,?_⟩
  have split := curve_six_split pu dd.le roots out
  rwa [mon.leadingCoeff,map_one,C_1,one_mul] at split

end
end A066023.Parametric
