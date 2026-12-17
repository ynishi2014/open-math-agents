import A066023WideFirst

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u w x : L}

theorem WideData.diff_ne (D : WideData g h u) (j : ℕ) : h-g^j ≠ 0 := by
  intro eq
  have e := congrArg (aeval (D.c 0)) eq
  rw [map_sub,map_zero,map_pow,(D.center _).1,(D.center _).2,one_pow] at e
  exact (curve_primitive_pow D.pu 0).ne_one (by decide) (sub_eq_zero.mp e)

theorem WideData.bad (D : WideData g h u) : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3) := by
  rintro (e|e|e|e)
  · exact D.diff_ne 0 (by rw [pow_zero,e,sub_self])
  · exact D.diff_ne 1 (by rw [pow_one,e,sub_self])
  · exact D.diff_ne 2 (by rw [e,sub_self])
  · exact D.diff_ne 3 (by rw [e,sub_self])

theorem WideData.high_same (D : WideData g h u) (pu : IsPrimitiveRoot w 7) {x y : L}
    (gx : aeval x g = w) (gy : aeval y g = w)
    {j : ℕ} (lo : 3 ≤ j) (hi : j < 7)
    (hx : aeval x h = w^j) (hy : aeval y h = w^j) : x = y := by
  let K := algebraicClosure ℚ L
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ L
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have nz : g^7-1 ≠ 0 := by
    intro e
    have d := congrArg natDegree e
    rw [←C_1,natDegree_sub_C,natDegree_pow,natDegree_zero] at d
    have := D.lo
    omega
  have tk (t) (gt : aeval t g = w) : t ∈ K := mem_algebraicClosure_iff.mpr
    ⟨g^7-1,nz,by rw [map_sub,map_pow,gt,pu.pow_eq_one,map_one,sub_self]⟩
  let U : K := ⟨w,mem_algebraicClosure_iff.mpr
    (show IsIntegral ℚ w from (pu.isIntegral (by decide)).tower_top).isAlgebraic⟩
  have pz : IsPrimitiveRoot (f U) 7 := by
    apply primitive_seven
    · rw [←map_pow,←map_one f]
      apply congrArg f
      apply K.val.injective
      rw [map_pow,map_one]; exact pu.pow_eq_one
    · intro e
      have ev := congrArg K.val (f.injective (e.trans (map_one f).symm))
      rw [map_one] at ev
      exact pu.ne_one (by decide) ev
  obtain ⟨_,high⟩ := curve_cyclotomic_points (by have := D.lo; omega) (by have := D.hi; omega)
    D.dh.le D.dv D.bad pz
  obtain ⟨z,_,_,_,_,uniq⟩ := high j lo hi
  have same (t : K) (gt : aeval (K.val t) g = w) (ht : aeval (K.val t) h = w^j) : f t = z := by
    apply uniq
    · rw [aeval_algHom_apply]
      apply congrArg f
      exact Subtype.ext ((aeval_algHom_apply K.val t g).symm.trans gt)
    · rw [aeval_algHom_apply,←map_pow]
      apply congrArg f
      exact Subtype.ext ((aeval_algHom_apply K.val t h).symm.trans (ht.trans (map_pow K.val U _).symm))
  exact congrArg K.val (f.injective ((same ⟨x,tk _ gx⟩ gx hx).trans
    (same ⟨y,tk _ gy⟩ gy hy).symm))


theorem wide_tower (pu : IsPrimitiveRoot w 7) (gx : aeval x g = w)
    (ix : IsIntegral ℚ x) :
    6 * Module.finrank ℚ⟮w⟯ (ℚ⟮w⟯)⟮x⟯ = (minpoly ℚ x).natDegree := by
  let K := ℚ⟮w⟯
  have iw : IsIntegral ℚ w := (pu.isIntegral (by decide)).tower_top
  have six : Module.finrank ℚ K = 6 := by
    rw [IntermediateField.adjoin.finrank iw,←cyclotomic_eq_minpoly_rat pu (by decide),
      natDegree_cyclotomic]; decide
  have sub : K ≤ ℚ⟮x⟯ := IntermediateField.adjoin_simple_le_iff.mpr
    (gx ▸ curve_aeval_field (IntermediateField.mem_adjoin_simple_self ℚ x) g)
  have eq : (K⟮x⟯).restrictScalars ℚ = ℚ⟮x⟯ := by
    exact (IntermediateField.restrictScalars_adjoin_eq_sup ℚ K {x}).trans (sup_eq_right.mpr sub)
  rw [←six,Module.finrank_mul_finrank]
  change Module.finrank ℚ ((K⟮x⟯).restrictScalars ℚ) = _
  rw [eq,IntermediateField.adjoin.finrank ix]

/-- Every point of a primitive fiber has relative degree at most five,
including points with one of the three low output labels. -/
theorem WideData.point_degree (D : WideData g h u)
    (pw : IsPrimitiveRoot w 7) (gx : aeval x g = w) :
    IsIntegral ℚ⟮w⟯ x ∧ Module.finrank ℚ⟮w⟯ (ℚ⟮w⟯)⟮x⟯ ≤ 5 := by
  have hz : g^7-1 ≠ 0 := by
    intro e
    have d := congrArg natDegree e
    rw [←C_1,natDegree_sub_C,natDegree_pow,natDegree_zero] at d
    have := D.lo
    omega
  have gv : aeval x (g^7-1) = 0 := by rw [map_sub,map_pow,gx,pw.pow_eq_one,map_one,sub_self]
  have ix := (show IsAlgebraic ℚ x from ⟨_,hz,gv⟩).isIntegral
  refine ⟨ix.tower_top,?_⟩
  obtain ⟨T,e⟩ := D.dv
  have f := congrArg (aeval x) e
  rw [map_sub,map_pow,map_one,map_mul,gv,zero_mul] at f
  obtain ⟨j,hj,he⟩ := pw.eq_pow_of_pow_eq_one (sub_eq_zero.mp f)
  by_cases hi : 3 ≤ j
  · obtain ⟨b,_,hb⟩ := D.high w pw
    let v : Fin 4 := ⟨j-3,by omega⟩
    have same : x = b v := D.high_same pw gx (hb v).2.1 hi hj he.symm
      (by rw [(hb v).2.2,show v.val+3 = j from Nat.sub_add_cancel hi])
    have mem := same.symm ▸ (hb v).1
    have one := IntermediateField.finrank_adjoin_simple_eq_one_iff.mpr
      (show x ∈ (⊥ : IntermediateField ℚ⟮w⟯ L) from
        IntermediateField.mem_bot.mpr ⟨⟨x,mem⟩,rfl⟩)
    exact one.le.trans (by decide)
  have ev : aeval x (h-g^j) = 0 := by rw [map_sub,map_pow,gx,he,sub_self]
  have ub := natDegree_le_of_dvd (minpoly.dvd ℚ x ev) (D.diff_ne j)
  have top := ub.trans (natDegree_sub_le ..)
  rw [natDegree_pow] at top
  have lim := Nat.mul_le_mul (show g.natDegree ≤ 11 from D.hi) (show j ≤ 2 by omega)
  rw [Nat.mul_comm g.natDegree] at lim
  have tower := wide_tower pw gx ix
  have := D.dh
  have := D.hi
  omega

end
end A066023.Parametric
