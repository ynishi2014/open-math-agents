import A066023WideTransfer

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (E : WideOpening B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideOpening.low_label {x : L} (small : D.v ≤ 1)
    (far : D.far ‖E.radius‖ x) (gx : (aeval x g)^7 = 1) (not1 : aeval x g ≠ 1) :
    ∃ j : Fin 3, aeval x h = (aeval x g)^j.val := by
  let w := aeval x g
  have pw : IsPrimitiveRoot w 7 := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 7)
    · exact (mem_nthRootsFinset (by decide) _).mpr gx
    · exact not1
  obtain ⟨T,e⟩ := D.dv
  have z := congrArg (aeval x) e
  rw [map_sub,map_pow,map_one,map_mul,map_sub,map_pow,gx,map_one,sub_self,zero_mul] at z
  obtain ⟨j,hj,lab⟩ := pw.eq_pow_of_pow_eq_one (sub_eq_zero.mp z)
  by_cases low : j ≤ 2
  · exact ⟨⟨j,by omega⟩,lab.symm⟩
  obtain ⟨a,ha,wa⟩ := D.pu.eq_pow_of_pow_eq_one gx
  have v : IsPrimitiveRoot (w^(j-D.v)) 7 := pw.pow_of_coprime _ (by
    have lo : 0 < j-D.v := by omega
    have hi : j-D.v < 7 := by omega
    generalize j-D.v = t at *; interval_cases t <;> decide)
  obtain ⟨i,hi,wi⟩ := D.pu.eq_pow_of_pow_eq_one v.pow_eq_one
  have pi : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at wi
    exact v.ne_one (by decide) wi.symm
  let b : Fin 7 := ⟨a,ha⟩
  let s : Fin 6 := ⟨i-1,by omega⟩
  have gt : aeval (D.t b s) g = w := (D.gt _ _).trans wa
  have ht : aeval (D.t b s) h = w^j := by
    rw [D.ht,show s.val+1 = i from Nat.sub_add_cancel pi,wi,
      show u^b.val = w from wa,←pow_add,Nat.sub_add_cancel (by omega)]
  have same := D.toWideData.high_same pw (x := x) rfl gt (j := j) (by omega) hj lab.symm ht
  have le := D.nearC b s
  rw [←same] at le
  exact ((far s).not_ge (le.trans (B.large.trans E.lower).le)).elim

theorem WideOpening.outside_bound (small : D.v ≤ 1) (Q : Fin 3 → ℚ[X])
    (rel : ∀ j : Fin 3, h-g^j.val = D.J*Q j) :
    (D.allPoly.roots.filter (D.far ‖E.radius‖)).card ≤
      (D.basePoly.roots.filter (D.far ‖E.radius‖)).card +
      ∑ j, (((Q j).map (algebraMap ℚ L)).roots.filter (D.far ‖E.radius‖)).card := by
  let far := D.far ‖E.radius‖
  let P (j) := ((Q j).map (algebraMap ℚ L)).roots.filter far
  have bd : D.allPoly.roots.filter far ≤ D.basePoly.roots.filter far + ∑ j, P j := by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases m : x ∈ D.allPoly.roots.filter far
    · obtain ⟨mm,fx⟩ := Multiset.mem_filter.mp m
      have gx := (mem_roots'.mp mm).2
      rw [IsRoot,WideData.allPoly,eval_sub,eval_pow,eval_map_algebraMap,eval_one,sub_eq_zero] at gx
      rw [Multiset.count_filter_of_pos fx,Multiset.count_add]
      by_cases o : aeval x g = 1
      · rw [D.ordinary_count o,Multiset.count_filter_of_pos fx]; omega
      obtain ⟨j,lab⟩ := E.low_label small fx gx o
      have one : D.allPoly.roots.count x ≤ (P j).count x := by
        unfold P; rw [Multiset.count_filter_of_pos fx]
        exact D.transfer gx o j.val lab (rel j)
      exact le_add_left (one.trans (Multiset.count_le_of_le x
        (Finset.single_le_sum (f := P) (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j))))
    · rw [Multiset.count_eq_zero.mpr m]; exact Nat.zero_le _
  simpa only [Multiset.card_add,Multiset.card_sum] using Multiset.card_le_card bd


end
end A066023.Parametric
