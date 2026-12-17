import A066023WideLarge

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue
theorem WideCluster.large_slope (M : B.Model) (high : 5 ≤ D.v) : False := by
  let s := 7-D.v
  have sv : D.v+s = 7 := by unfold s; have := D.slope; omega
  have sp : 0 < s := by unfold s; have := D.slope; omega
  obtain ⟨V,rep,ne,he⟩ := B.h_rep M
  let P := B.input M
  let T := V*P^s-C ((B.mu M)^7)
  have kz := B.unit_k M (B.nonunit_slope M (by omega))
  have hv := B.lower_power M rep 0 (Nat.zero_le _)
  have bound := B.budget_extra hv (by rw [pow_zero]; exact D.div)
  rw [pow_zero,pow_zero,mul_one,Polynomial.map_sub,Polynomial.map_C,natDegree_sub_C,
    ←C_1,natDegree_sub_C,kz] at bound
  have ud : h.natDegree-D.J.natDegree ≤ 27 := by
    have := D.degree; have := D.dh; have := D.hi; omega
  have ub := Nat.mul_le_mul_right B.group.card ud
  have small : (T.map curveRed).natDegree < B.group.card*7 := by
    unfold T P
    rw [Polynomial.map_sub,Polynomial.map_C,natDegree_sub_C,Polynomial.map_mul,Polynomial.map_pow,
      natDegree_mul ne (pow_ne_zero _ (B.input_ne M)),natDegree_pow,B.input_degree,kz,add_zero]
    have le := Nat.mul_le_mul_right B.group.card (show s ≤ 2 by omega)
    have two : 2 ≤ B.group.card := B.two
    omega
  have zero : T.map curveRed = 0 := by
    apply B.vanish_budget M small
    intro i hi
    let r := (curveRoot D.pu)^(i.val+1)
    have one : curveRed r = 1 := by
      have base : curveRed (curveRoot D.pu) = 1 := by
        rw [←map_one curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub,map_one]
        exact curve_pi_small D.pu
      unfold r; rw [map_pow,base,one_pow]
    refine ⟨V*P^s-C (r*(B.mu M)^7),?_,?_⟩
    · unfold T
      rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_C,
        map_mul,one,one_mul]
    ·
        intro a
        rw [eval_sub,eval_mul,eval_pow,eval_C,he,sub_eq_zero]
        change r*_ * ((B.input M).eval _)^s = r*_
        rw [mul_assoc,←pow_add,sv]
        apply congrArg (fun x => r*x)
        apply curveIn_inj
        rw [map_pow,map_pow,B.input_eval,B.point_eval,D.gt,mul_pow,←pow_mul,
          Nat.mul_comm a.val 7,pow_mul,D.pu.pow_eq_one,one_pow,mul_one]
        rfl

  unfold T P at zero
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    sub_eq_zero] at zero
  have e := congrArg natDegree zero
  rw [natDegree_mul ne (pow_ne_zero _ (B.input_ne M)),natDegree_pow,B.input_degree M,
    natDegree_C] at e
  have two : 2 ≤ B.group.card := B.two
  have := Nat.mul_pos sp (show 0 < B.group.card+B.k by omega)
  omega
theorem WideCluster.h_reduction (M : B.Model) :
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
    have := D.degree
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


theorem WideGrid.slope_le (D : WideGrid g h u) : D.v ≤ 3 := by
  obtain ⟨B⟩ := D.cluster
  obtain ⟨M⟩ := B.model
  by_contra! gt
  have high : 4 ≤ D.v := gt
  have unit := B.nonunit_slope M high
  have kz := B.unit_k M unit
  have deg := B.degree M
  rw [kz,add_zero] at deg
  obtain ⟨j,le,small⟩ := B.far_diff le_rfl B.outer_large M (unit ▸ curve_pi_small D.pu) deg
    (by rw [B.inside _ le_rfl]; exact kz)
  obtain ⟨V,rep,eq⟩ := B.h_reduction M
  let T := V-C (B.mu M ^ (D.v-j))*(B.input M)^j
  have rt : B.Rep (h-g^j) (M.coeff⁻¹^D.v) T := B.lower_power M rep j (by omega)
  have top : (T.map curveRed).natDegree = D.v*B.group.card := by
    unfold T
    rw [Polynomial.map_sub,eq,Polynomial.map_mul,Polynomial.map_pow,
      natDegree_sub_eq_left_of_natDegree_lt,natDegree_pow,B.input_degree,kz,add_zero]
    apply natDegree_mul_le.trans_lt
    rw [Polynomial.map_C,natDegree_C,zero_add,natDegree_pow,natDegree_pow,B.input_degree,kz,add_zero]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.lt_of_lt_of_le (by decide : 0 < 2) B.two)
  have nz : T.map curveRed ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [top]; exact Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le (by decide : 0 < 2) B.two)
  rw [←(B.red_count rt nz).2,top] at small
  exact small.not_ge (Nat.mul_le_mul_right _ high)


end
end A066023.Parametric
