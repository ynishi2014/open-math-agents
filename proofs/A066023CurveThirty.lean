import A066023CurveAnchor

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable (D : HigherData g h u)

abbrev HigherData.allPoly (_D : HigherData g h u) :=
  (g.map (algebraMap ℚ L))^7-1

theorem HigherData.all_degree : D.allPoly.natDegree = 7*g.natDegree := by
  unfold allPoly
  rw [←C_1,natDegree_sub_C,natDegree_pow,natDegree_map]

theorem HigherData.all_ne : D.allPoly ≠ 0 := by
  intro e
  have d := D.all_degree
  rw [e,natDegree_zero] at d
  have := D.lo
  omega

abbrev CurveThirty := Fin 6 ⊕ (Fin 6 × Fin 4)

theorem HigherData.thirty :
    ∃ t : CurveThirty → L, Function.Injective t ∧
      ∀ i, t i ∈ ℚ⟮u⟯ ∧ D.allPoly.eval (t i) = 0 := by
  choose y inj vals using fun i => D.high _ (curve_primitive_pow D.pu i)
  let t : CurveThirty → L := Sum.elim D.c (fun p => y p.1 p.2)
  have gx (i j) : aeval (y i j) g = u^(i.val+1) := (vals i j).2.1
  have ne (i j k) : D.c i ≠ y j k := by
    intro e
    have same := congrArg (fun x => aeval x g) e
    rw [(D.center _).1,gx] at same
    exact (curve_primitive_pow D.pu j).ne_one (by decide) same.symm
  refine ⟨t,?_,?_⟩
  · rintro (i|⟨i,j⟩) (k|⟨k,l⟩) eq
    · exact congrArg Sum.inl (D.inj eq)
    · exact (ne i k l eq).elim
    · exact (ne k i j eq.symm).elim
    · change y i j = y k l at eq
      have same := congrArg (fun x => aeval x g) eq
      rw [gx,gx] at same
      have ik := D.pu.pow_inj (by omega : i.val+1 < 7) (by omega : k.val+1 < 7) same
      have : i = k := Fin.ext (by omega)
      subst k
      rw [inj i eq]
  · rintro (i|⟨i,j⟩)
    · refine ⟨curve_centers_mem _ _ _,?_⟩
      change D.allPoly.eval (D.c i) = 0
      unfold allPoly
      rw [eval_sub,eval_pow,eval_map_algebraMap,(D.center _).1,one_pow,eval_one,sub_self]
    · constructor
      · have le : ℚ⟮u^(i.val+1)⟯ ≤ ℚ⟮u⟯ :=
          IntermediateField.adjoin_simple_le_iff.mpr
            (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) _)
        exact le (vals i j).1
      · change D.allPoly.eval (y i j) = 0
        unfold allPoly
        rw [eval_sub,eval_pow,eval_map_algebraMap,gx,
          (curve_primitive_pow D.pu i).pow_eq_one,eval_one,sub_self]

def HigherData.other := D.allPoly.roots.filter (fun x => x ∉ ℚ⟮u⟯)

theorem HigherData.other_bound : D.other.card ≤ 33 := by
  obtain ⟨t,inj,pts⟩ := D.thirty
  have div : ∏ i, (X-C (t i)) ∣ D.allPoly :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
      (fun i => dvd_iff_isRoot.mpr (pts i).2)
  have le : Finset.univ.val.map t ≤ D.allPoly.roots := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots D.all_ne _).mp
    rw [Multiset.map_map]; exact div
  let T := D.allPoly.roots.filter (fun x => x ∈ ℚ⟮u⟯)
  have eq : (Finset.univ.val.map t).filter (fun x => x ∈ ℚ⟮u⟯) = Finset.univ.val.map t := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact (pts i).1
  have m : 30 ≤ T.card := by
    have n := Multiset.card_le_card (Multiset.filter_le_filter (fun x => x ∈ ℚ⟮u⟯) le)
    rw [eq,Multiset.card_map] at n
    exact le_trans (by simp [CurveThirty]) n
  have e : T.card + D.other.card ≤ D.allPoly.natDegree := by
    unfold T HigherData.other
    rw [←Multiset.card_add,Multiset.filter_add_not]
    exact card_roots' _
  rw [D.all_degree] at e
  have := D.hi
  omega

end
end A066023.Parametric
