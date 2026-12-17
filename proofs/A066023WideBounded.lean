import A066023WideIdentify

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

theorem WideChart.v_growth (n : ℕ) (bound : 33*B.group.card < 6*(n+1)) :
    coeffGrowth T.V n ‖u-1‖ := by
  apply B.growth T.A.rep
  apply lt_of_le_of_lt _ bound
  apply Nat.mul_le_mul_right
  apply (natDegree_sub_le ..).trans
  rw [natDegree_pow]
  exact max_le (D.dh.le.trans (Nat.mul_le_mul_left _ D.hi)) (Nat.mul_le_mul D.slope_le D.hi)

theorem WideChart.product_bound (tr : B.group.card = 3) (k : B.k = 0) {n i : ℕ}
    (bound : (h-g^D.v).natDegree-D.J.natDegree ≤ 2*n+1)
    (sm : n+2 ≤ i) (degree : (T.V.map curveRed).natDegree+5 < i) :
    ‖curveIn (T.V.coeff i)‖ ≤ ‖u-1‖^2 := by
  have mem : B.wScale T.M ∈ ℚ⟮u⟯ := div_mem (pow_mem (inv_mem T.mem) _)
    (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _))
  obtain ⟨A,Q,R,y,eq,da,an,d0,ma,rd,rq,my⟩ := B.split_rep T.A.rep mem
    (D.extra_div _) (D.diff_ne _)
  change T.V = A*Q at eq
  have dq : (Q.map curveRed).natDegree+5 < i := by
    by_cases z : Q.map curveRed = 0
    · rw [z,natDegree_zero]; omega
    rwa [eq,Polynomial.map_mul,natDegree_mul an z,d0,k,zero_add] at degree
  have grow := B.growth rq (n := n) (by rw [tr,rd]; omega)
  rw [eq,coeff_mul,map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _)
  rintro ⟨a,b⟩ hab
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  change a+b = i at e
  change ‖curveIn (A.coeff a*Q.coeff b)‖ ≤ _
  rw [map_mul,norm_mul]
  by_cases big : 5 < a
  · rw [coeff_eq_zero_of_natDegree_lt (da.trans_lt big),map_zero,norm_zero,zero_mul]
    exact sq_nonneg _
  by_cases z : a = 0
  · apply (mul_le_of_le_one_left (norm_nonneg _) (curveIn_bound _)).trans
    exact (grow b).trans (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le (by omega))
  have na := wide_vanish_norm D.pu (ma a) (by
    rw [←coeff_map]; exact coeff_eq_zero_of_natDegree_lt (by omega))
  have nb := wide_vanish_norm D.pu (B.coeff_mem rq my b) (by
    rw [←coeff_map]; exact coeff_eq_zero_of_natDegree_lt (by omega))
  rw [sq]; exact mul_le_mul na nb (norm_nonneg _) (norm_nonneg _)

theorem WideChart.high_force (tr : B.group.card = 3) (top : T.top = true)
    {m : ℕ} (eq : D.v*(B.group.card+B.k) = m) (sm : m < 7) :
    ‖u-1‖^2 < ‖curveIn (T.V.coeff (m+14))‖ := by
  subst m
  let m := D.v*(B.group.card+B.k)
  have e : m/7 = 0 := Nat.div_eq_of_lt sm
  have ord : wideOrder B.group.card T.top (1+m/7) = 1 := by rw [tr,top,e]; rfl
  have check (k : ℕ) (hk : k < 5) (ne : k ≠ m/7) :
      1+1 ≤ wideWeight true m (m%7+7*k)+wideOrder B.group.card T.top (1+k) := by
    rw [tr,top,Nat.mod_eq_of_lt sm]
    simp only [wideWeight,if_true]
    change m < 7 at sm
    omega
  obtain ⟨l,hl,r,a⟩ := T.force_tail (by decide : 1 ≤ 6) (by omega : m < 35) T.u_top
    ord (by decide) T.u_high check
  rw [tr] at r
  rwa [show l = 2 by omega,Nat.mod_eq_of_lt sm] at a


end
end A066023.Parametric
