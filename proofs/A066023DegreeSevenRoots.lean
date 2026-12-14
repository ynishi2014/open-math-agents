import A066023CurveResidual

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped IntermediateField

/-- At degree seven the factor left after the sextic is rational linear.
In particular it divides H-1, with its full multiplicity. -/
theorem degree_seven_factors {g h : ℚ[X]} (deg : g.natDegree = 7)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) :
    ∃ (D A : ℚ[X]) (q r : ℚ), q ≠ 0 ∧ D.Monic ∧ Irreducible D ∧
      D.natDegree = 6 ∧ g-1 = D*(C q*(X-C r)) ∧ g.eval r = 1 ∧ h.eval r = 1 ∧
      (fiber g 1).count (algebraMap ℚ ℂ r) = 1 ∧
      ∀ x : L, IsPrimitiveRoot x 7 →
        aeval (aeval x A) D = 0 ∧ aeval (aeval x A) h = x ∧
        D.map (algebraMap ℚ L) = ∏ i : Fin 6, (X-C (curveCenters A x i)) := by
  obtain ⟨D,J,A,m,irr,dd,e,nj,dj,div,sec⟩ :=
    curve_residual_factor (by omega) (by omega) sm dv bad
  have one : J.natDegree = 1 := by omega
  let q := J.coeff 1
  have nz : q ≠ 0 := by
    unfold q
    rw [←one,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nj
  let r := -(J.coeff 0 / q)
  have j : J = C q*(X-C r) := by
    have z : q*r = -J.coeff 0 := by unfold r; rw [mul_neg,mul_div_cancel₀ _ nz]
    rw [mul_sub,←map_mul,z,map_neg,sub_neg_eq_add]
    exact eq_X_add_C_of_natDegree_le_one one.le
  have jr : J.eval r = 0 := by rw [j]; simp
  have gr : g.eval r = 1 := by
    have a := congrArg (eval r) e
    rw [eval_sub,eval_one,eval_mul,jr,mul_zero] at a
    exact sub_eq_zero.mp a
  have hr : h.eval r = 1 := by
    obtain ⟨k,hk⟩ := div
    have a := congrArg (eval r) hk
    rw [eval_sub,eval_one,eval_mul,jr,zero_mul] at a
    exact sub_eq_zero.mp a
  refine ⟨D,A,q,r,nz,m,irr,dd,by rw [←j,e],gr,hr,?_,sec⟩
  have mult : (outputs g h 1).count 1 = 1 := by
    have := (curve_singletons (by omega) (by omega) sm dv bad).2.1
    omega
  obtain ⟨t,_,_,_,count,uniq⟩ := curve_singleton_descent (by omega)
    (⊥ : IntermediateField ℚ ℂ) (one_mem _) (one_mem _) mult
  have rt : algebraMap ℚ ℂ r = t := by
    apply uniq
    · rw [aeval_def,eval₂_at_apply,gr,map_one]
    · rw [aeval_def,eval₂_at_apply,hr,map_one]
  rwa [rt]

/-- The four specified primitive labels have different points in the
global field, before any local splitting argument. -/
theorem degree_seven_primitive_points {g h : ℚ[X]} (deg : g.natDegree = 7)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {u : L} (pu : IsPrimitiveRoot u 7) :
    ∃ b : Fin 4 → L, Function.Injective b ∧ ∀ j,
      b j ∈ ℚ⟮u⟯ ∧ aeval (b j) g = u ∧ aeval (b j) h = u^(j.val+3) := by
  obtain ⟨z,pz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 7
  obtain ⟨_,high⟩ := curve_cyclotomic_points (by omega) (by omega) sm dv bad pz
  have ex (j : Fin 4) : ∃ b : L, b ∈ ℚ⟮u⟯ ∧ aeval b g = u ∧ aeval b h = u^(j.val+3) := by
    obtain ⟨t,tk,gt,ht,_⟩ := high (j.val+3) (by omega) (by omega)
    have iz : IsIntegral ℚ z := (pz.isIntegral (by decide)).tower_top
    change t ∈ (ℚ⟮z⟯).toSubalgebra at tk
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic iz.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at tk
    obtain ⟨B,hB⟩ := tk
    change aeval z B = t at hB
    refine ⟨aeval u B,?_,?_,?_⟩
    · have iu : IsIntegral ℚ u := (pu.isIntegral (by decide)).tower_top
      change aeval u B ∈ (ℚ⟮u⟯).toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic iu.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨B,rfl⟩
    · have e := curve_transfer pz pu (P := g.comp B) (Q := X)
        (by rw [aeval_comp,hB,gt,aeval_X])
      rwa [aeval_comp,aeval_X] at e
    · have e := curve_transfer pz pu (P := h.comp B) (Q := X^(j.val+3))
        (by rw [aeval_comp,hB,ht,map_pow,aeval_X])
      rwa [aeval_comp,map_pow,aeval_X] at e
  choose b hb using ex
  refine ⟨b,?_,hb⟩
  intro j k eq
  have e := congrArg (fun t => aeval t h) eq
  rw [(hb j).2.2,(hb k).2.2] at e
  have := pu.pow_inj (by omega) (by omega) e
  exact Fin.ext (by omega)

end
end A066023.Parametric
