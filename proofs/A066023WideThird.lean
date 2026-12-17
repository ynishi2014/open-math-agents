import A066023WideTriple

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (T : WideChart B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideChart.third_shape (pair : B.group.card = 2) (k : B.k = 1) :
    T.M.poly.map curveRed = X^3-X := by
  have s := T.p_shape
  rw [WideChart.P,WideCluster.input,Polynomial.map_add,Polynomial.map_C,pair,k,pow_one] at s
  exact add_right_cancel s

include T in
theorem WideChart.third_open (pair : B.group.card = 2) (k : B.k = 1) :
    (curveOpen D.basePoly.roots B.origin ‖B.scale‖).card = 1 := by
  have e := T.M.inside 0
  rw [map_zero,map_zero,mul_zero,add_zero,T.third_shape pair k] at e
  rw [←e,show (X^3-X : K[X]) = X*(X^2-1) by ring]
  have nn : ¬ IsRoot (X^2-1 : K[X]) 0 := by simp [IsRoot]
  rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero (by intro z; apply nn; simp [z])),
    rootMultiplicity_eq_zero nn,add_zero]
  simpa using (show rootMultiplicity (0:K) (X-C 0) = 1 from rootMultiplicity_X_sub_C_self)

include T in
theorem WideChart.third_points (pair : B.group.card = 2) (k : B.k = 1) :
    ∃ z : Fin 7 → CurveO, Function.Injective z ∧ (∀ a, curveRed (z a) = 0) ∧
      ∀ a, aeval (B.origin+B.scale*curveIn (z a)) g = u^a.val := by
  have points (a : Fin 7) : ∃ t : CurveO, curveRed t = 0 ∧
      aeval (B.origin+B.scale*curveIn t) g = u^a.val := by
    have sm : ‖u^a.val-1‖ < ‖T.M.coeff‖ := by
      have e := (curve_residue_power D.pu a.val).le
      rw [norm_div,div_le_iff₀ (curve_pi_pos D.pu),one_mul] at e
      exact e.trans_lt ((curve_pi_small D.pu).trans_le (B.large_norm _))
    have c := (T.M.small_shift sm B.scale_ne (D.shift_ne _)).2 0
    rw [map_zero,mul_zero,add_zero,T.third_open pair k] at c
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.zero_lt_one.trans_eq c.symm))
    obtain ⟨m,lt⟩ := Multiset.mem_filter.mp hx
    have p : ‖(x-B.origin)/B.scale‖ < 1 := by
      rw [norm_div,div_lt_iff₀ B.scale_pos,one_mul]; exact lt
    refine ⟨curveInt _ p.le,(curveRed_zero _).mpr p,?_⟩
    rw [curveInt_val,mul_div_cancel₀ _ B.scale_ne,add_sub_cancel]
    have e := (mem_roots'.mp m).2
    rwa [IsRoot,eval_sub,eval_C,eval_sub,eval_map_algebraMap,eval_one,sub_sub_sub_cancel_right,
      sub_eq_zero] at e
  choose z rz gz using points
  refine ⟨z,?_,rz,gz⟩
  intro a b e
  have f := gz a
  rw [e,gz] at f
  exact Fin.ext (D.pu.pow_inj a.isLt b.isLt f.symm)

theorem WideChart.at_zero {z : CurveO} (rz : curveRed z = 0)
    (gz : aeval (B.origin+B.scale*curveIn z) g = 1) :
    T.V.eval z = 0 := by
  let x := B.origin+B.scale*curveIn z
  have m : x ∈ D.basePoly.roots := by
    apply (mem_roots D.base_ne).mpr
    change (g.map (algebraMap ℚ L)-1).eval x = 0
    rw [eval_sub,eval_map_algebraMap,gz,eval_one,sub_self]
  rw [D.roots,Multiset.mem_add] at m
  have j : x ∈ D.extra := by
    apply m.resolve_left
    intro e
    obtain ⟨i,_,eq⟩ := Multiset.mem_map.mp e
    have near : ‖D.t 0 i-B.origin‖ < ‖B.scale‖ := by
      rw [D.at_zero,eq,show x = B.origin+B.scale*curveIn z from rfl,add_sub_cancel_left,norm_mul]
      exact mul_lt_of_lt_one_right B.scale_pos ((curveRed_zero _).mp rz)
    have hi := B.mem.mpr near.le
    have zero : curveRed (B.point hi 0) = 0 := by
      rw [curveRed_zero,B.point_val,WideCluster.coord,norm_div,div_lt_iff₀ B.scale_pos,one_mul]
      exact near
    rw [T.A.origin,T.ch _ hi] at zero
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr
      (by unfold higherCharacter; split <;> simp [diskIndex_ne]) zero
  have dv := D.extra_div D.v
  obtain ⟨Q,hQ⟩ := dv
  have e := (mem_roots'.mp j).2
  rw [IsRoot,eval_map_algebraMap] at e
  apply curveIn_inj
  rw [T.A.rep z,hQ,map_mul,e,zero_mul,mul_zero,map_zero]


end
end A066023.Parametric
