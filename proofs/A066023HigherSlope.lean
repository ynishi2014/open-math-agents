import A066023HigherVanish

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherCluster.h_reduction (M : B.Model) :
    ∃ V : CurveO[X], B.Rep h (M.coeff⁻¹^D.v) V ∧
      V.map curveRed = ((B.input M).map curveRed)^D.v := by
  have low : D.v ≤ 4 := le_of_not_gt (fun high => B.large_slope M high)
  obtain ⟨V,rep,_,he⟩ := B.h_rep M
  have val : B.Rep (h-g^D.v) (M.coeff⁻¹^D.v) (V-(B.input M)^D.v) := by
    intro x
    rw [eval_sub,eval_pow,map_sub,map_pow,rep,B.input_eval,map_sub,map_pow,mul_pow,mul_sub]
  have small : (h-g^D.v).natDegree < 42+D.J.natDegree := by
    apply (natDegree_sub_le ..).trans_lt
    rw [natDegree_pow]
    have := Nat.mul_le_mul_right g.natDegree low
    have := D.hi
    have := D.dh
    omega
  have one : curveRed (curveRoot D.pu) = 1 := by
    rw [←map_one curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub,map_one]
    exact curve_pi_small D.pu
  have zero := B.open_vanish M val (D.extra_div _) small
    (V-C ((curveRoot D.pu)^(B.main.val+1))*(B.input M)^D.v) (by
      rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
        map_pow curveRed,one,one_pow,C_1,one_mul]) (by
      intro a; rw [eval_sub,eval_mul,eval_pow,eval_C,he,sub_self])
  rw [Polynomial.map_sub,Polynomial.map_pow,sub_eq_zero] at zero
  exact ⟨V,rep,zero⟩

theorem HigherCluster.slope_budget :
    6*(D.v*(B.group.card+B.k)) ≤ (2*g.natDegree+5)*B.group.card + 6*B.k := by
  obtain ⟨M⟩ := B.model
  obtain ⟨V,rep,e⟩ := B.h_reduction M
  have rep' : B.Rep (h-1) (M.coeff⁻¹^D.v) (V-C ((B.mu M)^D.v)) := by
    intro x
    rw [eval_sub,eval_C,map_sub,rep,map_pow,HigherCluster.mu,curveInt_val,map_sub,map_one,
      mul_sub,mul_one]
  have le := B.budget_extra rep' D.div
  rw [Polynomial.map_sub,Polynomial.map_C,natDegree_sub_C,e,natDegree_pow,
    B.input_degree M,←C_1,natDegree_sub_C] at le
  exact le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by
    have := D.degree; have := D.dh; omega)) _)

theorem HigherGrid.slope_le (D : HigherGrid g h u) : D.v ≤ 3 := by
  obtain ⟨B⟩ := D.cluster
  by_contra! high
  have lb := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right (B.group.card+B.k) high)
  have ub := B.slope_budget
  have s := Nat.mul_le_mul_right B.group.card (show 2*g.natDegree+5 ≤ 23 by
    have := D.hi; omega)
  have two : 2 ≤ B.group.card := B.two
  omega

theorem HigherCluster.full_input_bound (full : B.group = Finset.univ) (three : D.v = 3) :
    B.k ≤ 2 := by
  have le := B.slope_budget
  rw [full,Finset.card_univ,Fintype.card_fin,three] at le
  have := D.hi
  omega

end
end A066023.Parametric
