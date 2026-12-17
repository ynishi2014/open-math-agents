import A066023WideData

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L} (D : WideData g h u)

/-- A closest root of the shifted polynomial gives the required norm,
even if none of the four distinguished points lies in the closed disk. -/
theorem WideData.first_disk (i : Fin 6) :
    ∃ (l : L) (_ : l ≠ 0) (M : DiskModel D.basePoly (D.c i) l),
      ‖M.coeff‖ = ‖u-1‖ ∧ aeval (D.c i+l) g = u ∧
      (∀ y : L, aeval y g = u → ‖l‖ ≤ ‖y-D.c i‖) := by
  let Q := D.basePoly - C (u-1)
  have mem (y : L) : y ∈ Q.roots.toFinset ↔ aeval y g = u := by
    rw [Multiset.mem_toFinset,mem_roots (D.shift_ne _),IsRoot]
    simp only [WideData.basePoly,eval_sub,eval_map_algebraMap,eval_one,eval_C,
      sub_eq_zero,sub_left_inj]
  obtain ⟨b,_,high⟩ := D.high u D.pu
  obtain ⟨y,hy,least⟩ := Finset.exists_min_image Q.roots.toFinset
    (fun t => ‖t-D.c i‖) ⟨b 0,(mem _).mpr (high 0).2.1⟩
  have gy := (mem y).mp hy
  let l := y-D.c i
  have ln : l ≠ 0 := by
    intro eq
    have e := congrArg (fun x => aeval x g) (sub_eq_zero.mp eq)
    rw [gy,(D.center i).1] at e
    exact D.pu.ne_one (by decide) e
  obtain ⟨M⟩ := disk_models D.base_ne (D.c i) l ln
  have yl : D.c i+l = y := by unfold l; abel
  refine ⟨l,ln,M,?_,by rw [yl,gy],fun x e => least x ((mem x).mpr e)⟩
  have low := M.bound 1
  rw [map_one,mul_one,yl] at low
  change ‖(g.map (algebraMap ℚ L)-1).eval y‖ ≤ ‖M.coeff‖ at low
  rw [eval_sub,eval_map_algebraMap,gy,eval_one] at low
  refine le_antisymm (le_of_not_gt fun gt => ?_) low
  have eq := (M.small_shift gt ln (D.shift_ne _)).2 0
  rw [map_zero,mul_zero,add_zero] at eq
  have pos : 0 < (curveOpen D.basePoly.roots (D.c i) ‖l‖).card := by
    apply Multiset.card_pos.mpr
    intro he
    apply Multiset.notMem_zero (D.c i)
    rw [←he]
    refine Multiset.mem_filter.mpr ⟨(mem_roots D.base_ne).mpr ?_,?_⟩
    · change (g.map (algebraMap ℚ L)-1).eval (D.c i) = 0
      rw [eval_sub,eval_map_algebraMap,(D.center i).1,eval_one,sub_self]
    · rw [sub_self,norm_zero]; exact norm_pos_iff.mpr ln
  rw [←eq] at pos
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp pos)
  obtain ⟨hx,lt⟩ := Multiset.mem_filter.mp hx
  exact lt.not_ge (least x (Multiset.mem_toFinset.mpr hx))

theorem WideData.residual_bound (i : Fin 6) (r : ℝ) :
    6 * (insideRoots D.extra (D.c i) r).card ≤ 5 * (D.group r i).card := by
  apply (D.mass_bound r i _ (curve_rational_roots_map D.J)).trans
  apply Nat.mul_le_mul_right
  rw [D.extra_card]
  have := D.hi
  omega

theorem WideData.output_bound (i : Fin 6) (r : ℝ) :
    6 * (insideRoots ((h-1).map (algebraMap ℚ L)).roots (D.c i) r).card ≤
      32 * (D.group r i).card := by
  apply (D.mass_bound r i _ (curve_rational_roots_map (h-1))).trans
  apply Nat.mul_le_mul_right
  apply (card_roots' _).trans
  rw [natDegree_map,←C_1,natDegree_sub_C]
  have := D.hi
  have := D.dh
  omega

end
end A066023.Parametric
