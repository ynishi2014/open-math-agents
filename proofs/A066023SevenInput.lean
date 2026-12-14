import A066023SevenCoords

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "J" => Option (Fin 6)
variable {g h : ℚ[X]} {u : L}
variable {D : SevenGrid g h u} (B : SevenCluster D)

theorem SevenCluster.far {i : J} (no : i ∉ B.group) :
    ‖B.scale / (B.origin-D.t 0 i)‖ < 1 := by
  have lt := lt_of_not_ge (mt B.mem.mpr no)
  rw [norm_div,norm_sub_rev,div_lt_iff₀ (B.scale_pos.trans lt),one_mul]
  exact lt

def SevenCluster.factor (i : J) : CurveO[X] :=
  if hi : i ∈ B.group then X - C (B.point hi 0)
  else 1 + C (curveInt _ (B.far hi).le) * X

def SevenCluster.product : CurveO[X] := ∏ i, B.factor i

theorem SevenCluster.factor_inside {i : J} (hi : i ∈ B.group) :
    B.factor i = X - C (B.point hi 0) := dif_pos hi

theorem SevenCluster.factor_outside {i : J} (hi : i ∉ B.group) :
    (B.factor i).map curveRed = 1 := by
  unfold SevenCluster.factor
  rw [dif_neg hi,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
    (curveRed_zero (curveInt _ (B.far hi).le)).mpr (B.far hi),C_0,zero_mul,add_zero]

theorem SevenCluster.factor_unit {i : J} (hi : i ∈ B.group) (a : Fin 7)
    (j : J) (ne : j ≠ i) : IsUnit ((B.factor j).eval (B.point hi a)) := by
  by_cases hj : j ∈ B.group
  · rw [B.factor_inside hj,eval_sub,eval_X,eval_C]
    exact curveO_unit (by rw [map_sub]; exact B.point_sep hi hj ne.symm a)
  · apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←IsLocalRing.residue_eq_zero_iff]
    change curveRed _ ≠ 0
    rw [←eval₂_at_apply,←eval_map,B.factor_outside hj,eval_one]
    exact one_ne_zero

theorem SevenCluster.product_order :
    (B.product.map curveRed).natDegree = B.group.card := by
  unfold SevenCluster.product
  rw [Polynomial.map_prod]
  have mono (i : J) : ((B.factor i).map curveRed).Monic := by
    by_cases hi : i ∈ B.group
    · rw [B.factor_inside hi]
      exact (monic_X_sub_C _).map _
    · rw [B.factor_outside hi]; exact monic_one
  have dn (i : J) : ((B.factor i).map curveRed).natDegree =
      if i ∈ B.group then 1 else 0 := by
    by_cases hi : i ∈ B.group
    · rw [if_pos hi,B.factor_inside hi,(monic_X_sub_C _).natDegree_map,natDegree_X_sub_C]
    · rw [if_neg hi,B.factor_outside hi,natDegree_one]
  rw [natDegree_prod_of_monic _ _ (fun i _ => mono i)]
  simp only [dn]
  rw [←Finset.sum_filter]
  simp

theorem SevenCluster.product_full (all : B.group = Finset.univ) :
    B.product.Monic ∧ B.product.natDegree = 7 := by
  have inAll (i : J) : i ∈ B.group := all.symm ▸ Finset.mem_univ i
  have eq : B.product = ∏ i : J, (X - C (B.point (inAll i) 0)) :=
    Finset.prod_congr rfl (fun i _ => B.factor_inside (inAll i))
  rw [eq,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  exact ⟨monic_prod_X_sub_C _ _,by simp⟩

theorem SevenCluster.product_split {i : J} (hi : i ∈ B.group) :
    ∃ Q : CurveO[X], B.product = (X-C (B.point hi 0))*Q ∧
      ∀ a, IsUnit (Q.eval (B.point hi a)) := by
  refine ⟨∏ j ∈ Finset.univ.erase i, B.factor j,?_,?_⟩
  · rw [←B.factor_inside hi,Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    rfl
  · intro a
    rw [eval_prod]
    exact IsUnit.prod_iff.mpr (fun j hj => B.factor_unit hi a j (Finset.mem_erase.mp hj).1)

theorem SevenCluster.product_link :
    ∃ d : L, ∀ x : CurveO,
      aeval (B.origin+B.scale*curveIn x) g - 1 = d * curveIn (B.product.eval x) := by
  let m (i : J) := if i ∈ B.group then B.scale else (B.origin-D.t 0 i)
  let P := g.map (algebraMap ℚ L) - C (1:L)
  have roots : P.roots = Finset.univ.val.map (D.t 0) := by simpa [P] using D.roots 0
  refine ⟨P.leadingCoeff * ∏ i, m i,?_⟩
  intro x
  have link (i : J) : B.origin+B.scale*curveIn x-D.t 0 i =
      m i * curveIn ((B.factor i).eval x) := by
    by_cases hi : i ∈ B.group
    · rw [B.factor_inside hi,eval_sub,eval_X,eval_C,map_sub,B.point_val,
        SevenCluster.coord,show m i = B.scale from if_pos hi,mul_sub,
        mul_div_cancel₀ _ B.scale_ne]
      ring
    · have nz : B.origin-D.t 0 i ≠ 0 := by
        apply norm_pos_iff.mp
        rw [norm_sub_rev]
        exact B.scale_pos.trans (lt_of_not_ge (mt B.mem.mpr hi))
      unfold SevenCluster.factor
      rw [dif_neg hi,eval_add,eval_mul,eval_one,eval_C,eval_X,map_add,map_one,
        map_mul,curveInt_val,show m i = B.origin-D.t 0 i from if_neg hi,
        mul_add,mul_one,←mul_assoc,mul_div_cancel₀ _ nz]
      ring
  have eq := (IsAlgClosed.splits P).eval_eq_prod_roots (B.origin+B.scale*curveIn x)
  rw [roots,Multiset.map_map] at eq
  change P.eval _ = P.leadingCoeff * ∏ i, (B.origin+B.scale*curveIn x-D.t 0 i) at eq
  simp only [link,Finset.prod_mul_distrib,←mul_assoc] at eq
  rw [SevenCluster.product,eval_prod,map_prod]
  exact (show P.eval (B.origin+B.scale*curveIn x) = _ by
    rw [show P = _ from rfl,eval_sub,eval_C,eval_map_algebraMap]).symm.trans eq

theorem SevenCluster.input_unit (pu : IsPrimitiveRoot u 7) :
    ∃ μ : CurveO, curveIn μ ≠ 0 ∧ ∀ i (hi : i ∈ B.group) (a : Fin 7),
      curveIn ((B.product + C μ).eval (B.point hi a)) = curveIn μ * u^a.val := by
  obtain ⟨d,link⟩ := B.product_link
  have eq (i) (hi : i ∈ B.group) (a) :
      u^a.val - 1 = d * curveIn (B.product.eval (B.point hi a)) := by
    simpa only [B.point_eval,D.gt] using link (B.point hi a)
  have hm : B.main ∈ B.group := B.main_mem
  have one : u-1 = d * curveIn (B.product.eval (B.point hm 1)) := by simpa using eq _ hm 1
  have nz : d ≠ 0 := by
    intro z
    rw [z,zero_mul] at one
    exact pu.ne_one (by decide) (sub_eq_zero.mp one)
  have bound : ‖d⁻¹‖ ≤ 1 := by
    obtain ⟨Q,e,_⟩ := B.product_split hm
    have lt : ‖curveIn (B.product.eval (B.point hm 1))‖ ≤ ‖u-1‖ := by
      rw [e,eval_mul,eval_sub,eval_X,eval_C,map_mul,map_sub,norm_mul,B.point_val,B.point_val]
      exact (mul_le_of_le_one_right (norm_nonneg _) (curveIn_bound _)).trans
        (by
          rw [B.coord_sub,norm_div]
          exact (div_le_div_of_nonneg_right (D.near _ _) B.scale_pos.le).trans (B.radius_le pu))
    have l := congrArg (fun x : L => ‖x‖) one
    rw [norm_mul] at l
    have ge : 1 ≤ ‖d‖ := by
      apply le_of_mul_le_mul_right _ (curve_pi_pos pu)
      rw [one_mul]
      exact l.le.trans (mul_le_mul_of_nonneg_left lt (norm_nonneg _))
    rw [norm_inv]; exact inv_le_one_of_one_le₀ ge
  refine ⟨curveInt _ bound,inv_ne_zero nz,?_⟩
  intro i hi a
  rw [eval_add,eval_C,map_add,curveInt_val]
  have h := eq i hi a
  field_simp
  linear_combination -h

theorem SevenCluster.input_degrees (μ : CurveO) :
    ((B.product+C μ).map curveRed).natDegree = B.group.card ∧
      (B.group = Finset.univ → ((B.product+C μ).map curveMod).Monic ∧
        ((B.product+C μ).map curveMod).natDegree = 7) := by
  constructor
  · rw [Polynomial.map_add,Polynomial.map_C,natDegree_add_C,B.product_order]
  · intro all
    obtain ⟨m,d⟩ := B.product_full all
    have mon := m.add_of_left (q := C μ) (degree_lt_degree (by rw [natDegree_C,d]; decide))
    exact ⟨mon.map _,by rw [mon.natDegree_map,natDegree_add_C,d]⟩

theorem SevenCluster.pure_factor {μ : CurveO}
    (he : ∀ i (hi : i ∈ B.group) (a : Fin 7),
      curveIn ((B.product+C μ).eval (B.point hi a)) = curveIn μ * u^a.val)
    (pu : IsPrimitiveRoot u 7) {S : Type*} [CommRing S] [Nontrivial S] [CharP S 7]
    (ρ : CurveO →+* S) {i : J} (hi : i ∈ B.group) :
    (localFactor (B.point hi)).map ρ = X^7 - C ((ρ (B.point hi 0))^7) := by
  obtain ⟨Q,e,unit⟩ := B.product_split hi
  apply curve_local_factor_reduction ρ (B.point_injective hi)
    (P := B.product + C μ) (d := μ) (Q := Q) (by rw [add_sub_cancel_right,e]) _ unit
  intro a
  apply curveIn_inj
  rw [map_pow,map_pow,he,mul_pow,←pow_mul,Nat.mul_comm a.val 7,pow_mul,
    pu.pow_eq_one,one_pow,mul_one]

end
end A066023.Parametric
