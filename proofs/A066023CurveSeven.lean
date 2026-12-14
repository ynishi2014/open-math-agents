import A066023CurveAffine

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField

theorem curve_six_rational {g h : ℚ[X]} (deg : g.natDegree = 6)
    {u : L} (pu : IsPrimitiveRoot u 7) {v : ℕ} {t : Fin 7 → Fin 6 → L}
    (gt : ∀ a i, aeval (t a i) g = u^a.val)
    (ht : ∀ a i, aeval (t a i) h = u^(i.val+1) * (u^a.val)^v)
    (roots : ∀ a, (g.map (algebraMap ℚ L) - C (u^a.val)).roots =
      Finset.univ.val.map (t a)) (a : Fin 7) (i : Fin 6) : t a i ∈ ℚ⟮u⟯ := by
  have mem := IntermediateField.mem_adjoin_simple_self ℚ u
  have wk := pow_mem mem a.val
  have yk := mul_mem (pow_mem mem (i.val+1)) (pow_mem wk v)
  obtain ⟨it,ub⟩ := curve_descend_degree (by omega) _ wk yk (gt a i) (ht a i)
  let f := fun j : Fin 6 => aeval (t a j) h
  have fi : Function.Injective f := by
    intro j k eq
    unfold f at eq
    rw [ht,ht] at eq
    have nz := pow_ne_zero v (pow_ne_zero a.val (pu.ne_zero (by decide)))
    have e := pu.pow_inj (by omega : j.val+1 < 7) (by omega : k.val+1 < 7)
      (mul_right_cancel₀ nz eq)
    exact Fin.ext (by omega)
  rw [roots,Multiset.map_map,←ht] at ub
  change (minpoly ℚ⟮u⟯ (t a i)).natDegree ≤ (Finset.univ.val.map f).count (f i) at ub
  rw [Multiset.count_map_eq_count' f _ fi,Multiset.count_eq_one_of_mem
    Finset.univ.nodup (Finset.mem_val.mpr (Finset.mem_univ i))] at ub
  have lb := minpoly.natDegree_pos it
  obtain ⟨x,eq⟩ := minpoly.natDegree_eq_one_iff.mp
    (show (minpoly ℚ⟮u⟯ (t a i)).natDegree = 1 by omega)
  exact eq ▸ x.property

/-- Package the affine pattern with the cyclotomic field of definition. -/
structure SixGrid (g h : ℚ[X]) (u : L) where
  A : ℚ[X]
  R : ℝ
  t : Fin 7 → Fin 6 → L
  v : ℕ
  low : v ≤ 2
  pos : 0 < R
  center : ∀ i, t 0 i = curveCenters A u i
  sep : ∀ i j, i ≠ j → R < ‖t 0 i - t 0 j‖
  gt : ∀ a i, aeval (t a i) g = u^a.val
  ht : ∀ a i, aeval (t a i) h = u^(i.val+1) * (u^a.val)^v
  near : ∀ a i, ‖t a i - t 0 i‖ ≤ R
  inj : Function.Injective (fun p : Fin 7 × Fin 6 => t p.1 p.2)
  rat : ∀ a i, t a i ∈ ℚ⟮u⟯
  roots : ∀ a, (g.map (algebraMap ℚ L) - C (u^a.val)).roots = Finset.univ.val.map (t a)

theorem curve_six_grid_exists {g h : ℚ[X]} (deg : g.natDegree = 6)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) {u : L} (pu : IsPrimitiveRoot u 7) :
    Nonempty (SixGrid g h u) := by
  obtain ⟨A,R,t,v,low,pos,cent,sep,values,inj,roots⟩ := curve_six_affine deg sm dv bad pu
  have gt (a i) := (values a i).1
  have ht (a i) := (values a i).2.1
  exact ⟨⟨A,R,t,v,low,pos,cent,sep,gt,ht,fun a i => (values a i).2.2,inj,
    curve_six_rational deg pu gt ht roots,roots⟩⟩

variable {g h : ℚ[X]} {u : L}

def sevenFactor (D : SixGrid g h u) (i : Fin 6) :=
  ∏ a : Fin 7, (X - C (D.t a i))

theorem curve_seven_factors (D : SixGrid g h u) (i : Fin 6) :
    (sevenFactor D i).Monic ∧ (sevenFactor D i).natDegree = 7 ∧
    sevenFactor D i ∣ h.map (algebraMap ℚ L) -
      C (u^(i.val+1)) * (g.map (algebraMap ℚ L))^D.v := by
  have inj : Function.Injective (fun a => D.t a i) := by
    intro a b e
    exact congrArg Prod.fst (D.inj (a₁ := (a,i)) (a₂ := (b,i)) e)
  refine ⟨monic_prod_X_sub_C _ _,?_,?_⟩
  · unfold sevenFactor
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)]
    simp
  · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
    intro a
    apply dvd_iff_isRoot.mpr
    rw [IsRoot,eval_sub,eval_mul,eval_C,eval_pow,eval_map_algebraMap,eval_map_algebraMap,
      D.gt,D.ht,sub_self]

theorem curve_seven_product (pu : IsPrimitiveRoot u 7) (D : SixGrid g h u) (deg : g.natDegree = 6) :
    let P := (g.map (algebraMap ℚ L))^7-1
    P = C P.leadingCoeff * ∏ i : Fin 6, sevenFactor D i := by
  intro P
  let r (p : Fin 7 × Fin 6) := D.t p.1 p.2
  have div : ∏ p, (X-C (r p)) ∣ P := by
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C D.inj)
    intro p
    apply dvd_iff_isRoot.mpr
    rw [IsRoot,show P = (g.map (algebraMap ℚ L))^7-1 from rfl,eval_sub,eval_pow,
      eval_map_algebraMap,D.gt,eval_one,←pow_mul,Nat.mul_comm,pow_mul]
    rw [pu.pow_eq_one,one_pow,sub_self]
  have ub : P.natDegree ≤ (∏ p, (X-C (r p))).natDegree := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),←C_1,natDegree_sub_C,
      natDegree_pow,natDegree_map,deg]
    simp
  have eq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C _ _) div ub
  rw [Fintype.prod_prod_type,Finset.prod_comm] at eq
  exact eq

end
end A066023.Parametric
