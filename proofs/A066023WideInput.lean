import A066023WideCoords

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7



variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)

abbrev WideCluster.Model := DiskModel D.basePoly B.origin B.scale

theorem WideCluster.model : Nonempty B.Model := disk_models D.base_ne _ _ B.scale_ne

theorem WideCluster.degree (M : B.Model) :
    (M.poly.map curveRed).natDegree = B.group.card+B.k := by
  rw [M.closed,B.inside _ le_rfl,D.roots]
  unfold insideRoots
  rw [Multiset.filter_add,Multiset.card_add,Multiset.filter_map,Multiset.card_map]
  rfl

theorem WideCluster.red_point {i : Fin 6} (hi : i ∈ B.group) (a) :
    curveRed (B.point hi a) = curveRed (B.point hi 0) := by
  rw [←sub_eq_zero,←map_sub,curveRed_zero,map_sub,B.point_val,B.point_val]
  exact B.coord_small a i

theorem WideCluster.vanish (M : B.Model) {i : Fin 6} (hi : i ∈ B.group) :
    M.poly.eval (B.point hi 0) = 0 := by
  have e := M.eval (B.point hi 0)
  rw [B.point_eval,eval_sub,eval_map_algebraMap,D.gt,eval_one,
    Fin.val_zero,pow_zero,sub_self] at e
  exact curveIn_inj (((mul_eq_zero.mp e.symm).resolve_left M.nonzero).trans (map_zero _).symm)

theorem WideCluster.simple_root (M : B.Model) {i : Fin 6} (hi : i ∈ B.group) :
    rootMultiplicity (curveRed (B.point hi 0)) (M.poly.map curveRed) ≤ 1 := by
  rw [M.inside,B.point_eval,D.at_zero]
  have sep (j) (ne : j ≠ i) : ‖B.scale‖ ≤ ‖D.c j-D.c i‖ := by
    simpa only [D.at_zero] using B.minimum j i ne
  have bound := D.open_bound i _ sep (g-1)
  rw [Polynomial.map_sub,Polynomial.map_one,←C_1 (R := ℚ),natDegree_sub_C] at bound
  have := D.hi
  unfold WideData.basePoly
  omega

theorem WideCluster.split (M : B.Model) {i : Fin 6} (hi : i ∈ B.group) :
    ∃ Q : CurveO[X], M.poly = (X-C (B.point hi 0))*Q ∧
      ∀ a, IsUnit (Q.eval (B.point hi a)) := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot M.poly (B.point hi 0) from B.vanish M hi)
  refine ⟨Q,hQ,fun a => ?_⟩
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [←IsLocalRing.residue_eq_zero_iff]
  change curveRed _ ≠ 0
  rw [←eval₂_at_apply,←eval_map,B.red_point hi a]
  intro root
  have double := (rootMultiplicity_le_iff M.nz _ _).mp (B.simple_root M hi)
  apply double
  rw [hQ,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,pow_succ,
    pow_one]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr root)

theorem WideCluster.large_norm (M : B.Model) : 1 ≤ ‖M.coeff‖ := by
  have hi := B.main_mem
  obtain ⟨Q,e,_⟩ := B.split M hi
  have lt : ‖curveIn (M.poly.eval (B.point hi 1))‖ ≤ ‖u-1‖ := by
    rw [e,eval_mul,eval_sub,eval_X,eval_C,map_mul,map_sub,norm_mul,B.point_val,B.point_val]
    apply (mul_le_of_le_one_right (norm_nonneg _) (curveIn_bound _)).trans
    rw [B.coord_sub,norm_div]
    exact (div_le_div_of_nonneg_right (D.near _ _) B.scale_pos.le).trans (B.radius_le D.pu)
  have one := M.eval (B.point hi 1)
  rw [B.point_eval,eval_sub,eval_map_algebraMap,D.gt,
    Fin.val_one,pow_one,eval_one] at one
  have eq := congrArg (fun x : L => ‖x‖) one
  rw [norm_mul] at eq
  apply le_of_mul_le_mul_right _ (curve_pi_pos D.pu)
  rw [one_mul]
  exact eq.le.trans (mul_le_mul_of_nonneg_left lt (norm_nonneg _))

def WideCluster.mu (M : B.Model) : CurveO :=
  curveInt (M.coeff⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (B.large_norm M))

abbrev WideCluster.input (M : B.Model) := M.poly+C (B.mu M)

theorem WideCluster.input_degree (M : B.Model) :
    ((B.input M).map curveRed).natDegree = B.group.card+B.k := by
  rw [WideCluster.input,Polynomial.map_add,Polynomial.map_C,natDegree_add_C,B.degree M]

theorem WideCluster.input_ne (M : B.Model) : (B.input M).map curveRed ≠ 0 := by
  intro z
  have e := B.input_degree M
  rw [z,natDegree_zero] at e
  have two : 2 ≤ B.group.card := B.two
  omega

theorem WideCluster.input_eval (M : B.Model) (x : CurveO) :
    curveIn ((B.input M).eval x) = M.coeff⁻¹ * aeval (B.origin+B.scale*curveIn x) g := by
  have e := M.eval x
  rw [eval_sub,eval_map_algebraMap,eval_one] at e
  rw [WideCluster.input,eval_add,eval_C,map_add,WideCluster.mu,curveInt_val,
    eq_add_of_sub_eq e,mul_add,inv_mul_cancel_left₀ M.nonzero,mul_one]

theorem WideCluster.pure_factor (M : B.Model) {S : Type*} [CommRing S] [Nontrivial S] [CharP S 7]
    (ρ : CurveO →+* S) {i : Fin 6} (hi : i ∈ B.group) :
    (localFactor (B.point hi)).map ρ = X^7 - C ((ρ (B.point hi 0))^7) := by
  obtain ⟨Q,e,unit⟩ := B.split M hi
  apply curve_local_factor_reduction ρ (B.point_injective hi)
    (P := B.input M) (d := B.mu M) (Q := Q) (by rw [WideCluster.input,add_sub_cancel_right,e]) _ unit
  intro a
  apply curveIn_inj
  rw [map_pow,map_pow,B.input_eval,B.point_eval,D.gt,mul_pow,←pow_mul,Nat.mul_comm a.val 7,pow_mul,
    D.pu.pow_eq_one,one_pow,mul_one]
  rfl


end
end A066023.Parametric
