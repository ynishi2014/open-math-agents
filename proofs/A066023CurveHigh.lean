import A066023CurvePoints

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical

/-- Transfer the six-point list into the complex numbers simultaneously.
The field embedded here consists only of the elements algebraic over ℚ. -/
theorem curve_high_unique {g h : ℚ[X]} (deg : g.natDegree = 6)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) {u : L} (pu : IsPrimitiveRoot u 7)
    {t : Fin 6 → L} (inj : Function.Injective t) (gt : ∀ i, aeval (t i) g = u)
    {b : Fin 6 → Fin 7} (lab : ∀ i, aeval (t i) h = u^(b i).val) :
    ∀ j : ℕ, 3 ≤ j → j < 7 → ∃! i, (b i).val = j := by
  let K := algebraicClosure ℚ L
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ L
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have d : (g^7-1).natDegree = 42 := by rw [←C_1,natDegree_sub_C,natDegree_pow,deg]
  have nz : g^7-1 ≠ 0 := by intro eq; rw [eq,natDegree_zero] at d; omega
  have tk (i) : t i ∈ K := mem_algebraicClosure_iff.mpr
    ⟨g^7-1,nz,by rw [map_sub,map_pow,gt,pu.pow_eq_one,map_one,sub_self]⟩
  have uk : u ∈ K := mem_algebraicClosure_iff.mpr
    (show IsIntegral ℚ u from (pu.isIntegral (by decide)).tower_top).isAlgebraic
  let T (i) : K := ⟨t i,tk i⟩
  let U : K := ⟨u,uk⟩
  let x (i) := f (T i)
  let z := f U
  have pz : IsPrimitiveRoot z 7 := by
    apply primitive_seven
    · change (f U)^7 = 1
      rw [←map_pow,←map_one f]
      apply congrArg f
      apply K.val.injective
      rw [map_pow,map_one]; exact pu.pow_eq_one
    · intro e
      have eq := f.injective (e.trans (map_one f).symm)
      have ev := congrArg K.val eq
      rw [map_one] at ev
      exact pu.ne_one (by decide) ev
  have gx (i) : aeval (x i) g = z := by
    unfold x z
    rw [aeval_algHom_apply]
    apply congrArg f
    exact Subtype.ext ((aeval_algHom_apply K.val (T i) g).symm.trans (gt i))
  have hx (i) : aeval (x i) h = z^(b i).val := by
    unfold x z
    rw [aeval_algHom_apply,←map_pow]
    apply congrArg f
    apply Subtype.ext
    exact (aeval_algHom_apply K.val (T i) h).symm.trans ((lab i).trans (map_pow K.val U _).symm)
  have ix : Function.Injective x := by
    intro i j eq
    exact inj (congrArg K.val (f.injective eq))
  have roots : fiber g z = Finset.univ.val.map x := by
    apply curve_roots_six _ ix
    · intro i
      rw [eval_sub,eval_C,eval_map_algebraMap,gx,sub_self]
    · rw [natDegree_sub_C,natDegree_map,deg]
  obtain ⟨_,high⟩ := curve_cyclotomic_points (by omega) (by omega) sm dv bad pz
  intro j lo hi
  obtain ⟨y,_,gy,hy,_,uniq⟩ := high j lo hi
  have mem := curve_fiber_mem (by omega) gy
  rw [roots] at mem
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp mem
  subst y
  exact ⟨i,pz.pow_inj (b i).isLt hi ((hx i).symm.trans hy),
    fun k ek => ix (uniq _ (gx k) (by rw [hx,ek]))⟩

end
end A066023.Parametric
