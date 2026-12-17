import A066023WidePure

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {P : L[X]} {u c z l r w : L}

theorem wide_inside (s : Multiset L) (same : ‖r‖ = ‖l‖) (close : ‖z-c‖ ≤ ‖l‖) :
    insideRoots s z ‖r‖ = insideRoots s c ‖l‖ := by
  rw [same]
  unfold insideRoots
  apply Multiset.filter_congr
  intro x _
  constructor
  · exact fun b => (curve_ultra _ z _).trans (max_le b close)
  · rw [norm_sub_rev] at close
    exact fun b => (curve_ultra _ c _).trans (max_le b close)

theorem wide_mass_same (s : Multiset L) (same : ‖r‖ = ‖l‖) (close : ‖z-c‖ ≤ ‖l‖) :
    curveMass s z ‖r‖ = curveMass s c ‖l‖ := by
  rw [same]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro x _
  apply le_antisymm
  · exact max_le (le_max_left ..)
      ((curve_ultra _ c _).trans (max_le_max_right _ close))
  · rw [norm_sub_rev] at close
    exact max_le (le_max_left ..)
      ((curve_ultra _ z _).trans (max_le_max_right _ close))

theorem wide_move (M : DiskModel P c l) (nz : P ≠ 0) (ln : l ≠ 0)
    (same : ‖r‖ = ‖l‖) (close : ‖z-c‖ ≤ ‖l‖) (size : ‖M.coeff‖ = ‖w‖) :
    ∃ N : DiskModel P z r, N.coeff = w := by
  obtain ⟨N⟩ := disk_models nz z r (norm_pos_iff.mp (same.symm ▸ norm_pos_iff.mpr ln))
  have wn : w ≠ 0 := norm_pos_iff.mp (size ▸ norm_pos_iff.mpr M.nonzero)
  have eq : ‖N.coeff‖ = ‖w‖ := by rw [N.norm,wide_mass_same _ same close,←M.norm,size]
  have one : ‖N.coeff/w‖ = 1 := by rw [norm_div,eq,div_self (norm_ne_zero_iff.mpr wn)]
  let a := curveInt _ one.le
  let Q := C a * N.poly
  have na : curveRed a ≠ 0 := fun h => ((curveRed_zero a).mp h).ne one
  have qn : Q.map curveRed ≠ 0 := by
    unfold Q; rw [Polynomial.map_mul,Polynomial.map_C]; exact mul_ne_zero (C_ne_zero.mpr na) N.nz
  have link : curveScale P z r = C w * Q.map curveIn := by
    unfold Q a; rw [N.scaled,Polynomial.map_mul,Polynomial.map_C,curveInt_val,←mul_assoc,
      ←map_mul,mul_div_cancel₀ _ wn]
  obtain ⟨cc,op⟩ := N.counts wn qn link
  exact ⟨⟨w,Q,wn,link,eq.symm.trans N.norm,qn,cc,op⟩,rfl⟩

theorem wide_separate {g h : ℚ[X]} {D : WideData g h u}
    (N : DiskModel (h.map (algebraMap ℚ L)-1) (D.c 0) l)
    (ln : l ≠ 0) (size : ‖N.coeff‖ = ‖u-1‖)
    {j} (hj : j ∈ D.group ‖l‖ 0) (ne : j ≠ 0) : ‖D.c j-D.c 0‖ = ‖l‖ := by
  have le := (Finset.mem_filter.mp hj).2
  let z := curveInt ((D.c j-D.c 0)/l) (by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr ln),one_mul]; exact le)
  apply le_antisymm le
  by_contra! lt
  have zero : curveRed z = 0 := by
    rw [curveRed_zero,curveInt_val,norm_div,div_lt_iff₀ (norm_pos_iff.mpr ln),one_mul]
    exact lt
  have small : ‖curveIn (N.poly.eval z-N.poly.eval 0)‖ < 1 := by
    rw [←curveRed_zero,map_sub,←eval₂_at_apply,←eval_map,←eval₂_at_apply,←eval_map,
      zero,map_zero,sub_self]
  have e : u^(j.val+1)-u = N.coeff*curveIn (N.poly.eval z-N.poly.eval 0) := by
    rw [map_sub,mul_sub,←N.eval,←N.eval,curveInt_val,mul_div_cancel₀ _ ln,add_sub_cancel,
      map_zero,mul_zero,add_zero,eval_sub,eval_sub,eval_map_algebraMap,eval_map_algebraMap,
      (D.center j).2,(D.center 0).2,eval_one,eval_one,sub_sub_sub_cancel_right]
    simp
  have p := curve_primitive_pow D.pu (⟨j.val-1,by omega⟩ : Fin 6)
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ j.val)] at p
  have v := congrArg norm e
  rw [pow_succ,←sub_one_mul,norm_mul,curve_pi_eq p D.pu,show ‖u‖ = 1 by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 7 ≠ 0)).mp
      rw [←norm_pow,D.pu.pow_eq_one,norm_one,one_pow],
    mul_one,norm_mul,size] at v
  exact (mul_lt_of_lt_one_right (curve_pi_pos D.pu) small).ne v.symm


end
end A066023.Parametric
