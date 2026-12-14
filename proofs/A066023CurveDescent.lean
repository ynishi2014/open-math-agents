import A066023CurveFibers

namespace A066023.Parametric
open Polynomial IntermediateField
open scoped IntermediateField Classical
noncomputable section

theorem curve_descend_degree {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (K : IntermediateField ℚ F) {w y t : F} (wk : w ∈ K) (yk : y ∈ K)
    (gt : aeval t g = w) (ht : aeval t h = y) :
    IsIntegral K t ∧ (minpoly K t).natDegree ≤ ((g.map (algebraMap ℚ F) - C w).roots.map fun x => aeval x h).count y := by
  let W : K := ⟨w,wk⟩
  let Y : K := ⟨y,yk⟩
  let D := g.map (algebraMap ℚ K) - C W
  let E := h.map (algebraMap ℚ K) - C Y
  have dg : aeval t D = 0 := by
    unfold D
    rw [map_sub,aeval_map_algebraMap,aeval_C,gt]
    exact sub_self _
  have dh : aeval t E = 0 := by
    unfold E
    rw [map_sub,aeval_map_algebraMap,aeval_C,ht]
    exact sub_self _
  have dn : D ≠ 0 := by
    intro e
    have eq := congrArg natDegree e
    unfold D at eq
    rw [natDegree_sub_C,natDegree_map,natDegree_zero] at eq
    omega
  refine ⟨(show IsAlgebraic K t from ⟨D,dn,dg⟩).isIntegral,?_⟩
  let M := (minpoly K t).map (algebraMap K F)
  have inc : M.roots ≤ (g.map (algebraMap ℚ F) - C w).roots := by
    have le := roots.le_of_dvd (map_ne_zero dn (f := algebraMap K F))
      (Polynomial.map_dvd (algebraMap K F) (minpoly.dvd K t dg))
    unfold D at le
    rw [Polynomial.map_sub,Polynomial.map_map,←IsScalarTower.algebraMap_eq,Polynomial.map_C] at le
    exact le
  have values (x : F) (hx : x ∈ M.roots) : aeval x h = y := by
    have zero : aeval x (minpoly K t) = 0 := by
      rw [←eval_map_algebraMap]
      exact (mem_roots'.mp hx).2
    obtain ⟨p,hp⟩ := minpoly.dvd K t dh
    have vanish : aeval x E = 0 := by rw [hp,map_mul,zero,zero_mul]
    unfold E at vanish
    rw [map_sub,aeval_map_algebraMap,aeval_C] at vanish
    exact sub_eq_zero.mp vanish
  have ub := Multiset.count_le_of_le y (Multiset.map_le_map (f := fun x => aeval x h) inc)
  rw [Multiset.map_congr (g := fun _ => y) rfl values, Multiset.map_const',
    Multiset.count_replicate_self,←(IsAlgClosed.splits M).natDegree_eq_card_roots] at ub
  unfold M at ub
  rw [natDegree_map] at ub
  exact ub

/-- A single occurrence of an output determines a unique input in any
intermediate field containing both coordinates. Its input root is simple. -/
theorem curve_singleton_descent {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (K : IntermediateField ℚ ℂ) {w y : ℂ} (wk : w ∈ K) (yk : y ∈ K)
    (one : (outputs g h w).count y = 1) :
    ∃ t : ℂ, t ∈ K ∧ aeval t g = w ∧ aeval t h = y ∧ (fiber g w).count t = 1 ∧
      ∀ u : ℂ, aeval u g = w → aeval u h = y → u = t := by
  unfold outputs at one
  rw [Multiset.count_map] at one
  obtain ⟨t,e⟩ := Multiset.card_eq_one.mp one
  have mem : t ∈ (fiber g w).filter (fun x => y = aeval x h) := by rw [e]; simp
  obtain ⟨gt,ht⟩ := Multiset.mem_filter.mp mem
  have root := of_fiber gt
  have hval := ht.symm
  obtain ⟨it,ub⟩ := curve_descend_degree pos K wk yk root hval
  unfold fiber toComplex at one
  rw [Multiset.count_map,one] at ub
  have lb := minpoly.natDegree_pos it
  obtain ⟨a,ha⟩ := minpoly.natDegree_eq_one_iff.mp (show (minpoly K t).natDegree = 1 by omega)
  refine ⟨t,ha ▸ a.property,root,hval,?_,?_⟩
  · have c := congrArg (Multiset.count t) e
    rw [Multiset.count_filter_of_pos (p := fun x => y = aeval x h) (a := t) ht] at c
    simpa using c
  · intro u gu hu
    have um : u ∈ (fiber g w).filter (fun x => y = aeval x h) :=
      Multiset.mem_filter.mpr ⟨curve_fiber_mem pos gu,hu.symm⟩
    rw [e] at um
    exact Multiset.mem_singleton.mp um

/-- Coordinates used in the disk argument, with their actual multiplicities.
The field is the global cyclotomic field, with no splitting assumption. -/
theorem curve_cyclotomic_points {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (small : g.natDegree < 12) (sm : h.natDegree ≤ 3*g.natDegree)
    (dv : g^7-1 ∣ h^7-1) (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {z : ℂ} (pr : IsPrimitiveRoot z 7) :
    (∀ i : ℕ, 0 < i → i < 7 →
      ∃ t : ℂ, t ∈ ℚ⟮z⟯ ∧ aeval t g = 1 ∧ aeval t h = z^i ∧ (fiber g 1).count t = 1 ∧
        ∀ u : ℂ, aeval u g = 1 → aeval u h = z^i → u = t) ∧
    (∀ j : ℕ, 3 ≤ j → j < 7 →
      ∃ t : ℂ, t ∈ ℚ⟮z⟯ ∧ aeval t g = z ∧ aeval t h = z^j ∧ (fiber g z).count t = 1 ∧
        ∀ u : ℂ, aeval u g = z → aeval u h = z^j → u = t) := by
  obtain ⟨_,_,single⟩ := curve_singletons pos small sm dv bad
  have zk : z ∈ ℚ⟮z⟯ := IntermediateField.mem_adjoin_simple_self ℚ z
  constructor
  · intro i lo hi
    have pc : IsPrimitiveRoot (z^i) 7 :=
      pr.pow_of_coprime i (by interval_cases i <;> decide)
    exact curve_singleton_descent pos _ (one_mem _) (pow_mem zk i) (single _ pc).1
  · intro j lo hi
    exact curve_singleton_descent pos _ zk (pow_mem zk j) ((single _ pr).2 j lo hi)

end
end A066023.Parametric
