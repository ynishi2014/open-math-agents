import A066023CurveLocalFactors

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField

variable {g h : ℚ[X]} {u : L}
variable {D : SixGrid g h u} {W : L[X]} (B : CurveCluster D W)

theorem CurveCluster.input_unit (pu : IsPrimitiveRoot u 7) :
    ∃ μ : CurveO, curveIn μ ≠ 0 ∧ ∀ i (hi : i ∈ B.group) (a : Fin 7),
      curveIn ((B.product + C μ).eval (B.point hi a)) = curveIn μ * u^a.val := by
  obtain ⟨d,link⟩ := B.product_link
  have eq (i) (hi : i ∈ B.group) (a) :
      u^a.val - 1 = d * curveIn (B.product.eval (B.point hi a)) := by
    simpa only [B.point_eval,D.gt] using link (B.point hi a)
  have hm : B.main ∈ B.group := centerGroup_mem.mpr (by simp [B.scale_pos.le])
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
        (curve_field_gap pu (sub_mem (B.coord_mem _ _) (B.coord_mem _ _)) (B.coord_small _ _))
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

theorem CurveCluster.input_degrees (μ : CurveO) :
    ((B.product+C μ).map curveRed).natDegree = B.group.card ∧
      (B.group = Finset.univ → ((B.product+C μ).map curveMod).Monic ∧
        ((B.product+C μ).map curveMod).natDegree = 6) := by
  constructor
  · rw [Polynomial.map_add,Polynomial.map_C,natDegree_add_C,B.product_order]
  · intro all
    obtain ⟨m,d⟩ := B.product_full all
    have mon := m.add_of_left (q := C μ) (degree_lt_degree (by rw [natDegree_C,d]; decide))
    exact ⟨mon.map _,by rw [mon.natDegree_map,natDegree_add_C,d]⟩

theorem CurveCluster.pure_factor {μ : CurveO}
    (he : ∀ i (hi : i ∈ B.group) (a : Fin 7),
      curveIn ((B.product+C μ).eval (B.point hi a)) = curveIn μ * u^a.val)
    (pu : IsPrimitiveRoot u 7) {S : Type*} [CommRing S] [Nontrivial S] [CharP S 7]
    (ρ : CurveO →+* S) {i : Fin 6} (hi : i ∈ B.group) :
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
