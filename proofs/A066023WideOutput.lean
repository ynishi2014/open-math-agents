import A066023WideBudget

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7



variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)

theorem WideCluster.normal (M : B.Model) (W : ℚ[X]) (m : L)
    (small : W.natDegree < 42) (κ : Fin 6 → CurveO)
    (out : ∀ a i, m * aeval (D.t a i) W =
      curveIn (κ i)*(M.coeff⁻¹*u^a.val)^D.v) :
    ∃ V : CurveO[X], B.Rep W m V ∧ ∀ i (hi : i ∈ B.group) a,
      V.eval (B.point hi a) = κ i * ((B.input M).eval (B.point hi a))^D.v := by
  suffices ∃ V : CurveO[X], B.Rep W m V by
    obtain ⟨V,rep⟩ := this
    refine ⟨V,rep,fun i hi a => curveIn_inj ?_⟩
    rw [rep,map_mul,map_pow,B.input_eval,B.point_eval,D.gt,out]
  by_cases z : W = 0
  · exact ⟨0,by intro x; simp [z]⟩
  obtain ⟨N⟩ := disk_models ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr z)
    B.origin B.scale B.scale_ne
  let y := m*N.coeff
  have val (x : CurveO) : y*curveIn (N.poly.eval x) =
      m * aeval (B.origin+B.scale*curveIn x) W := by
    rw [←eval_map_algebraMap,N.eval,mul_assoc]
  have le : ‖y‖ ≤ 1 := by
    by_contra! gt
    have yn : y ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1).trans gt)
    have lt : ‖y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ gt
    let w := curveInt _ lt.le
    apply N.nz
    apply B.vanish_budget M
    · rw [N.closed,B.inside _ le_rfl]
      have d := D.mass_bound ‖B.scale‖ B.main _ (curve_rational_roots_map W)
      rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at d
      have all := d.trans (Nat.mul_le_mul_right _ (show W.natDegree ≤ 41 by omega))
      change 6 * (insideRoots (W.map (algebraMap ℚ L)).roots (D.c B.main) ‖B.scale‖).card ≤ 41*B.group.card at all
      have two : 2 ≤ B.group.card := B.two
      omega
    intro i hi
    refine ⟨N.poly-C (w*κ i)*(B.input M)^D.v,?_,fun a => ?_⟩
    · rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,map_mul,
        (curveRed_zero w).mpr lt,zero_mul,C_0,zero_mul,sub_zero]
    · apply curveIn_inj
      rw [eval_sub,eval_mul,eval_C,eval_pow,map_sub,map_mul,map_mul,map_pow,map_zero,
        B.input_eval,B.point_eval,D.gt,sub_eq_zero,show curveIn w = y⁻¹ from rfl,mul_assoc,
        ←out,←B.point_eval hi a,←val,inv_mul_cancel_left₀ yn]
  refine ⟨C (curveInt y le)*N.poly,fun x => ?_⟩
  rw [eval_mul,eval_C,map_mul,curveInt_val,val]

theorem WideCluster.main_order (M : B.Model) (v : ℕ) :
    rootMultiplicity (curveRed (B.point B.main_mem 0)) (((B.input M).map curveRed)^v) ≤ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero v (B.input_ne M)) (B.input_ne M))]
    apply Nat.add_le_add ih
    by_cases z : curveRed (B.mu M) = 0
    · rw [WideCluster.input,Polynomial.map_add,Polynomial.map_C,z,C_0,add_zero]
      exact B.simple_root M _
    · rw [rootMultiplicity_eq_zero]
      · exact Nat.zero_le _
      · rw [IsRoot,eval_map,eval₂_at_apply,WideCluster.input,eval_add,B.vanish M,
          zero_add,eval_C]
        exact z

theorem WideCluster.h_rep (M : B.Model) :
    ∃ V : CurveO[X], B.Rep h (M.coeff⁻¹^D.v) V ∧ V.map curveRed ≠ 0 ∧
      ∀ i (hi : i ∈ B.group) a, V.eval (B.point hi a) =
        (curveRoot D.pu)^(i.val+1) * ((B.input M).eval (B.point hi a))^D.v := by
  have low : h.natDegree < 42 := by have := D.hi; have := D.dh; omega
  obtain ⟨V,rep,eq⟩ := B.normal M h (M.coeff⁻¹^D.v) low
    (fun i => (curveRoot D.pu)^(i.val+1)) (by
      intro a i
      rw [D.ht,map_pow,show curveIn (curveRoot D.pu) = u from rfl,mul_pow]; ring)
  refine ⟨V,rep,?_,eq⟩
  intro z
  have hi := B.main_mem
  have div := curve_local_output curveRed (B.point_injective hi) (B.pure_factor M curveRed hi)
    (eq _ hi)
  have one : curveRed (curveRoot D.pu) = 1 := by
    rw [←map_one curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub,map_one]
    exact curve_pi_small D.pu
  rw [z,map_pow curveRed,one,one_pow,C_1,one_mul,zero_sub,dvd_neg, map_pow (C : CurveResidue →+* _),
    ←sub_pow_char] at div
  exact (rootMultiplicity_le_iff (pow_ne_zero D.v (B.input_ne M)) _ 6).mp
    ((B.main_order M D.v).trans (by have := D.slope; omega)) div


end
end A066023.Parametric
