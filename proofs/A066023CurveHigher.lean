import A066023CurveSevenFinal

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

theorem curve_four_primitive_points {g h : ℚ[X]} (pos : 0 < g.natDegree) (small : g.natDegree < 12)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {u : L} (pu : IsPrimitiveRoot u 7) :
    ∃ b : Fin 4 → L, Function.Injective b ∧ ∀ j,
      b j ∈ ℚ⟮u⟯ ∧ aeval (b j) g = u ∧ aeval (b j) h = u^(j.val+3) := by
  obtain ⟨z,pz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 7
  obtain ⟨_,high⟩ := curve_cyclotomic_points pos small sm dv bad pz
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

/-- Cyclotomic data for the two remaining degrees. The residual
polynomial and its full root multiset are retained. -/
structure HigherData (g h : ℚ[X]) (u : L) where
  pu : IsPrimitiveRoot u 7
  lo : 8 ≤ g.natDegree
  hi : g.natDegree ≤ 9
  dh : h.natDegree < 3*g.natDegree
  dv : g^7-1 ∣ h^7-1
  D : ℚ[X]
  J : ℚ[X]
  A : ℚ[X]
  degree : J.natDegree + 6 = g.natDegree
  nz : J ≠ 0
  div : J ∣ h-1
  fac : g-1 = D*J
  centers : ∀ x : L, IsPrimitiveRoot x 7 →
    aeval (aeval x A) D = 0 ∧ aeval (aeval x A) h = x ∧
    D.map (algebraMap ℚ L) = ∏ i : Fin 6, (X-C (curveCenters A x i))
  high : ∀ x : L, IsPrimitiveRoot x 7 →
    ∃ b : Fin 4 → L, Function.Injective b ∧ ∀ j,
      b j ∈ ℚ⟮x⟯ ∧ aeval (b j) g = x ∧ aeval (b j) h = x^(j.val+3)

variable {g h : ℚ[X]} {u : L}

theorem curve_higher_data (lo : 8 ≤ g.natDegree) (hi : g.natDegree ≤ 9)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    Nonempty (HigherData g h u) := by
  obtain ⟨D,J,A,_,_,_,fac,nz,deg,d,sec⟩ :=
    curve_residual_factor (by omega) (by omega) sm dv bad
  exact ⟨⟨pu,lo,hi,(curve_singletons (by omega) (by omega) sm dv bad).1,dv,D,J,A,deg,nz,d,
    fac,sec,fun _ p => curve_four_primitive_points (by omega) (by omega) sm dv bad p⟩⟩

variable (D : HigherData g h u)

abbrev HigherData.c := curveCenters D.A u
abbrev HigherData.extra := (D.J.map (algebraMap ℚ L)).roots

theorem HigherData.center (i : Fin 6) :
    aeval (D.c i) g = 1 ∧ aeval (D.c i) h = u^(i.val+1) := by
  have e := D.centers _ (curve_primitive_pow D.pu i)
  refine ⟨sub_eq_zero.mp ?_,e.2.1⟩
  have d : aeval (D.c i) D.D = 0 := e.1
  have f := congrArg (aeval (D.c i)) D.fac
  rwa [map_sub,map_one,map_mul,d,zero_mul] at f

theorem HigherData.inj : Function.Injective D.c := by
  intro i j e
  have same := congrArg (fun x => aeval x h) e
  rw [(D.center i).2,(D.center j).2] at same
  have ij := D.pu.pow_inj (by omega : i.val+1 < 7) (by omega : j.val+1 < 7) same
  exact Fin.ext (by omega)

theorem HigherData.extra_card : D.extra.card = g.natDegree-6 := by
  unfold HigherData.extra
  rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
  have := D.degree
  omega

theorem HigherData.roots :
    (g.map (algebraMap ℚ L)-1).roots = Finset.univ.val.map D.c + D.extra := by
  have nz : (g-1).map (algebraMap ℚ L) ≠ 0 := by
    intro e
    have d := congrArg natDegree e
    rw [natDegree_map,←C_1,natDegree_sub_C,natDegree_zero] at d
    have := D.lo
    omega
  rw [D.fac,Polynomial.map_mul] at nz
  rw [←Polynomial.map_one (algebraMap ℚ L),←Polynomial.map_sub,D.fac,
    Polynomial.map_mul,roots_mul nz]
  congr 1
  apply curve_roots_six _ D.inj
  · intro i; rw [eval_map_algebraMap]; exact (D.centers _ (curve_primitive_pow D.pu i)).1
  · rw [(D.centers u D.pu).2.2,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp

theorem HigherData.extra_div (v : ℕ) :
    D.J ∣ h-g^v := by
  have e : D.J ∣ g-1 := ⟨D.D,by rw [mul_comm]; exact D.fac⟩
  have ev : D.J ∣ g^v-1 := by
    simpa using e.trans (sub_dvd_pow_sub_pow g 1 v)
  simpa using dvd_sub D.div ev

theorem HigherData.avoid (i : Fin 6) : D.c i ∉ D.extra := by
  intro mem
  have root := (mem_roots'.mp mem).2
  rw [IsRoot,eval_map_algebraMap] at root
  obtain ⟨Q,hQ⟩ := D.div
  have e := congrArg (aeval (D.c i)) hQ
  rw [map_sub,map_one,map_mul,root,zero_mul,(D.center i).2] at e
  exact (curve_primitive_pow D.pu i).ne_one (by decide) (sub_eq_zero.mp e)

end
end A066023.Parametric
