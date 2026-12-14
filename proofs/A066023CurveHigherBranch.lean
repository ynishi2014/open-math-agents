import A066023CurveGap

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u l : L} {D : HigherData g h u} {i : Fin 6}

theorem HigherData.point (M : DiskModel D.basePoly (D.c i) l)
    (size : ‖M.coeff‖ = ‖u-1‖) (ln : l ≠ 0)
    (deg : (M.poly.map curveRed).natDegree = 1) (a : Fin 7) :
    ∃! x : L, aeval x g = u^a.val ∧ ‖x-D.c i‖ ≤ ‖l‖ := by
  let t := u^a.val-1
  have le : ‖t‖ ≤ ‖M.coeff‖ := by
    have e := (curve_residue_power D.pu a.val).le
    rw [norm_div,div_le_iff₀ (curve_pi_pos D.pu),one_mul] at e
    rw [size]; exact e
  let T := insideRoots (D.basePoly-C t).roots (D.c i) ‖l‖
  have card : T.card = 1 := (M.shift_count le ln (D.shift_ne t) (by omega)).trans deg
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp card
  have iff (y : L) : (aeval y g = u^a.val ∧ ‖y-D.c i‖ ≤ ‖l‖) ↔ y = x := by
    conv_rhs => rw [←Multiset.mem_singleton,←hx]
    unfold T insideRoots
    rw [Multiset.mem_filter,mem_roots (D.shift_ne t),IsRoot,HigherData.basePoly,
      eval_sub,eval_sub,eval_map_algebraMap,eval_one,eval_C,sub_eq_zero]
    simp [t]
  exact ⟨x,(iff x).mpr rfl,fun y => (iff y).mp⟩

variable (D : HigherData g h u)

theorem HigherData.branch (i : Fin 6) (lm : l ∈ ℚ⟮u⟯)
    (sep : ∀ j, j ≠ i → ‖l‖ < ‖D.c j-D.c i‖)
    (extra : ∀ t ∈ D.extra, ‖l‖ < ‖t-D.c i‖)
    (b : Fin 7 → L) (gt : ∀ a, aeval (b a) g = u^a.val)
    (near : ∀ a, ‖b a-D.c i‖ ≤ ‖l‖) :
    ∃ B : CurveBranch u b, B.c = D.c i ∧ ∀ j, j ≠ i → ‖B.l‖ ≤ ‖D.c j-D.c i‖ := by
  let T := Finset.univ.erase i
  let s := T.val.map D.c + D.extra
  have mem (j) (ne : j ≠ i) : D.c j ∈ s := Multiset.mem_add.mpr
    (.inl (Multiset.mem_map.mpr ⟨j,Finset.mem_val.mpr (Finset.mem_erase.mpr
      ⟨ne,Finset.mem_univ _⟩),rfl⟩))
  have outside (r) (hr : r ∈ s) :
      ‖l‖ < ‖D.c i-r‖ ∧ ‖l‖/‖u-1‖ ≤ ‖D.c i-r‖ := by
    rcases Multiset.mem_add.mp hr with ht|ht
    · obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp ht
      have ne := (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1
      rw [norm_sub_rev]
      exact ⟨sep j ne,D.radius_gap i lm sep j ne⟩
    · exact ⟨by rw [norm_sub_rev]; exact extra r ht,D.extra_far i _ (D.radius_gap i lm sep) r ht⟩
  have fac (a) : u^a.val-1 = D.basePoly.leadingCoeff * (b a-D.c i) *
      (s.map (fun r => b a-r)).prod := by
    have e := (IsAlgClosed.splits D.basePoly).eval_eq_prod_roots (b a)
    rw [D.roots,Multiset.map_add,Multiset.prod_add,Multiset.map_map] at e
    change D.basePoly.eval _ = D.basePoly.leadingCoeff *
      ((∏ j, (b a-D.c j))*(D.extra.map (fun r => b a-r)).prod) at e
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_assoc,←mul_assoc] at e
    rw [show D.basePoly.eval (b a) = u^a.val-1 by
      unfold HigherData.basePoly; rw [eval_sub,eval_map_algebraMap,gt,eval_one]] at e
    unfold s; rw [Multiset.map_add,Multiset.prod_add,Multiset.map_map]
    exact e
  obtain ⟨B,orig,far⟩ := curve_branch_of_radius D.pu _ _ s ‖l‖
    (fun r hr => (outside r hr).1) near fac (by
      intro r hr z _ _ eq _
      apply le_trans _ (outside r hr).2
      rw [le_div_iff₀ (curve_pi_pos D.pu),eq]; exact near _)
  exact ⟨B,orig,fun j ne => by rw [norm_sub_rev]; exact far _ (mem j ne)⟩

end
end A066023.Parametric
