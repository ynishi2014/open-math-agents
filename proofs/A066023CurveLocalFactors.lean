import A066023CurveCoords

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField

variable {g h : ℚ[X]} {u : L}
variable {D : SixGrid g h u} {W : L[X]} (B : CurveCluster D W)

theorem CurveCluster.far {i : Fin 6} (no : i ∉ B.group) :
    ‖B.scale / (B.origin-D.t 0 i)‖ < 1 := by
  have lt := lt_of_not_ge (mt centerGroup_mem.mpr no)
  rw [norm_div,norm_sub_rev,div_lt_iff₀ (B.scale_pos.trans lt),one_mul]
  exact lt

def CurveCluster.factor (i : Fin 6) : CurveO[X] :=
  if hi : i ∈ B.group then X - C (B.point hi 0)
  else 1 + C (curveInt _ (B.far hi).le) * X

def CurveCluster.product : CurveO[X] := ∏ i, B.factor i

theorem CurveCluster.factor_inside {i : Fin 6} (hi : i ∈ B.group) :
    B.factor i = X - C (B.point hi 0) := dif_pos hi

theorem CurveCluster.factor_outside {i : Fin 6} (hi : i ∉ B.group) :
    (B.factor i).map curveRed = 1 := by
  unfold CurveCluster.factor
  rw [dif_neg hi,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
    (curveRed_zero (curveInt _ (B.far hi).le)).mpr (B.far hi),C_0,zero_mul,add_zero]

theorem CurveCluster.factor_unit {i : Fin 6} (hi : i ∈ B.group) (a : Fin 7)
    (j : Fin 6) (ne : j ≠ i) : IsUnit ((B.factor j).eval (B.point hi a)) := by
  by_cases hj : j ∈ B.group
  · rw [B.factor_inside hj,eval_sub,eval_X,eval_C]
    exact curveO_unit (by rw [map_sub]; exact B.point_sep hi hj ne.symm a)
  · apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←IsLocalRing.residue_eq_zero_iff]
    change curveRed _ ≠ 0
    rw [←eval₂_at_apply,←eval_map,B.factor_outside hj,eval_one]
    exact one_ne_zero

theorem CurveCluster.product_order :
    (B.product.map curveRed).natDegree = B.group.card := by
  unfold CurveCluster.product
  rw [Polynomial.map_prod]
  have mono (i : Fin 6) : ((B.factor i).map curveRed).Monic := by
    by_cases hi : i ∈ B.group
    · rw [B.factor_inside hi]
      exact (monic_X_sub_C _).map _
    · rw [B.factor_outside hi]; exact monic_one
  have dn (i : Fin 6) : ((B.factor i).map curveRed).natDegree =
      if i ∈ B.group then 1 else 0 := by
    by_cases hi : i ∈ B.group
    · rw [if_pos hi,B.factor_inside hi,(monic_X_sub_C _).natDegree_map,natDegree_X_sub_C]
    · rw [if_neg hi,B.factor_outside hi,natDegree_one]
  rw [natDegree_prod_of_monic _ _ (fun i _ => mono i)]
  simp only [dn]
  rw [←Finset.sum_filter]
  simp

theorem CurveCluster.product_full (all : B.group = Finset.univ) :
    B.product.Monic ∧ B.product.natDegree = 6 := by
  have inAll (i : Fin 6) : i ∈ B.group := all.symm ▸ Finset.mem_univ i
  have eq : B.product = ∏ i : Fin 6, (X - C (B.point (inAll i) 0)) :=
    Finset.prod_congr rfl (fun i _ => B.factor_inside (inAll i))
  rw [eq,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  exact ⟨monic_prod_X_sub_C _ _,by simp⟩

theorem CurveCluster.product_split {i : Fin 6} (hi : i ∈ B.group) :
    ∃ Q : CurveO[X], B.product = (X-C (B.point hi 0))*Q ∧
      ∀ a, IsUnit (Q.eval (B.point hi a)) := by
  refine ⟨∏ j ∈ Finset.univ.erase i, B.factor j,?_,?_⟩
  · rw [←B.factor_inside hi,Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    rfl
  · intro a
    rw [eval_prod]
    exact IsUnit.prod_iff.mpr (fun j hj => B.factor_unit hi a j (Finset.mem_erase.mp hj).1)

theorem CurveCluster.product_link :
    ∃ d : L, ∀ x : CurveO,
      aeval (B.origin+B.scale*curveIn x) g - 1 = d * curveIn (B.product.eval x) := by
  let m (i : Fin 6) := if i ∈ B.group then B.scale else (B.origin-D.t 0 i)
  let P := g.map (algebraMap ℚ L) - C (1:L)
  have roots : P.roots = Finset.univ.val.map (D.t 0) := by simpa [P] using D.roots 0
  refine ⟨P.leadingCoeff * ∏ i, m i,?_⟩
  intro x
  have link (i : Fin 6) : B.origin+B.scale*curveIn x-D.t 0 i =
      m i * curveIn ((B.factor i).eval x) := by
    by_cases hi : i ∈ B.group
    · rw [B.factor_inside hi,eval_sub,eval_X,eval_C,map_sub,B.point_val,
        CurveCluster.coord,show m i = B.scale from if_pos hi,mul_sub,
        mul_div_cancel₀ _ B.scale_ne]
      ring
    · have nz : B.origin-D.t 0 i ≠ 0 := by
        apply norm_pos_iff.mp
        rw [norm_sub_rev]
        exact B.scale_pos.trans (lt_of_not_ge (mt centerGroup_mem.mpr hi))
      unfold CurveCluster.factor
      rw [dif_neg hi,eval_add,eval_mul,eval_one,eval_C,eval_X,map_add,map_one,
        map_mul,curveInt_val,show m i = B.origin-D.t 0 i from if_neg hi,
        mul_add,mul_one,←mul_assoc,mul_div_cancel₀ _ nz]
      ring
  have eq := (IsAlgClosed.splits P).eval_eq_prod_roots (B.origin+B.scale*curveIn x)
  rw [roots,Multiset.map_map] at eq
  change P.eval _ = P.leadingCoeff * ∏ i, (B.origin+B.scale*curveIn x-D.t 0 i) at eq
  simp only [link,Finset.prod_mul_distrib,←mul_assoc] at eq
  rw [CurveCluster.product,eval_prod,map_prod]
  exact (show P.eval (B.origin+B.scale*curveIn x) = _ by
    rw [show P = _ from rfl,eval_sub,eval_C,eval_map_algebraMap]).symm.trans eq

end
end A066023.Parametric
