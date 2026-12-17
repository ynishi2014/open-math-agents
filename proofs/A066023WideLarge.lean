import A066023WideFar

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

theorem WideCluster.sparse (M : B.Model) :
    ∃ j : ℕ, j ≤ 3 ∧ (curveOpen ((h-g^j).map (algebraMap ℚ L)).roots
      (D.c B.main) ‖B.scale‖).card ≤ 3 := by
  have sep (a d : Fin 6) (ne : a ≠ d) : ‖B.scale‖ ≤ ‖D.c a-D.c d‖ := by
    simpa only [D.at_zero] using B.minimum a d ne
  have sepi := fun a => sep a B.main
  obtain ⟨N,e⟩ := wide_move M D.base_ne B.scale_ne (r := B.scale) rfl (z := D.c B.main)
    (by rw [B.start]) (w := M.coeff) rfl
  have many := D.outside_many N (by rw [e]; exact (curve_pi_small D.pu).trans_le (B.large_norm M))
    B.scale_ne sep
  obtain ⟨j,x,Q,le,far,gx,eq,nq,dq,xq⟩ := D.foreign_diff many
  have lb := D.toWideData.foreign_six far gx Q nq xq
  have ub := D.open_account Q B.main sep
  have empty : curveOpen D.extra (D.c B.main) ‖B.scale‖ = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨mem,lt⟩ := Multiset.mem_filter.mp hx
    rw [norm_sub_rev] at lt
    exact (D.extra_far B.main _ sepi _ mem).not_gt lt
  have mn := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (D.diff_ne j)
  rw [eq,Polynomial.map_mul] at mn
  refine ⟨j,le,?_⟩
  rw [eq,Polynomial.map_mul,roots_mul mn,curveOpen,Multiset.filter_add,←curveOpen,empty,zero_add,←curveOpen]
  omega


theorem WideCluster.lower_power (M : B.Model) {V : CurveO[X]} (rep : B.Rep h (M.coeff⁻¹^D.v) V)
    (j : ℕ) (small : j ≤ D.v) :
    B.Rep (h-g^j) (M.coeff⁻¹^D.v) (V-C (B.mu M ^ (D.v-j))*(B.input M)^j) := by
  intro x
  rw [eval_sub,eval_mul,eval_C,eval_pow,map_sub,map_mul,map_pow,map_pow,rep,B.input_eval,
    map_sub,map_pow,mul_sub,WideCluster.mu,curveInt_val,mul_pow,←mul_assoc,←pow_add,
    Nat.sub_add_cancel small]

theorem WideCluster.nonunit_slope (M : B.Model) (high : 4 ≤ D.v) : ‖M.coeff‖ = 1 := by
  apply le_antisymm _ (B.large_norm M)
  by_contra! gt
  have mu : curveRed (B.mu M) = 0 := by
    rw [curveRed_zero,WideCluster.mu,curveInt_val,norm_inv]
    exact inv_lt_one_of_one_lt₀ gt
  obtain ⟨V,rep,nv,he⟩ := B.h_rep M
  obtain ⟨j,small,ub⟩ := B.sparse M
  let T := V-C (B.mu M ^ (D.v-j))*(B.input M)^j
  have rt := B.lower_power M rep j (by omega)
  have red : T.map curveRed = V.map curveRed := by
    unfold T; rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,map_pow,mu,
      zero_pow (by omega),C_0,zero_mul,sub_zero]
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (D.diff_ne j)
  obtain ⟨N⟩ := disk_models ne B.origin B.scale B.scale_ne
  have mn := pow_ne_zero D.v (inv_ne_zero M.nonzero)
  have inside := (N.counts (Q := T) (inv_ne_zero mn) (red.trans_ne nv) (by
    rw [show T.map curveIn = _ from B.link rt,←mul_assoc,←map_mul,inv_mul_cancel₀ mn,C_1,one_mul])).2
    (B.point B.main_mem 0)
  rw [B.point_eval,D.at_zero,red] at inside
  let z := curveRed (B.point B.main_mem 0)
  have dv := curve_local_output curveRed (B.point_injective B.main_mem)
    (B.pure_factor M curveRed B.main_mem) (he _ B.main_mem)
  rw [map_pow (C : K →+* K[X]),←sub_pow_char] at dv
  have sm : X-C z ∣ (B.input M).map curveRed := by
    rw [dvd_iff_isRoot,IsRoot,eval_map,eval₂_at_apply,WideCluster.input,eval_add,
      B.vanish M,zero_add,eval_C]; exact mu
  have di : (X-C z)^4 ∣ V.map curveRed :=
    (dvd_sub_left (dvd_mul_of_dvd_right ((pow_dvd_pow _ high).trans
      (pow_dvd_pow_of_dvd sm _)) _)).mp ((pow_dvd_pow (X-C z) (by decide : 4 ≤ 7)).trans dv)
  have lb := (le_rootMultiplicity_iff nv).mpr di
  unfold z at lb
  omega


end
end A066023.Parametric
