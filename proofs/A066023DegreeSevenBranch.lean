import A066023CurveBranchInput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable (D : SevenGrid g h u)
local notation "I" => Option (Fin 6)

theorem SevenGrid.center_mem (i : I) : D.t 0 i ∈ ℚ⟮u⟯ := by
  cases i with
  | none => rw [D.rational]; exact IntermediateField.algebraMap_mem _ _
  | some i => rw [D.center]; exact curve_centers_mem _ _ _

theorem SevenGrid.branch (pu : IsPrimitiveRoot u 7) (i : I) :
    ∃ B : CurveBranch u (fun a => D.t a i), B.c = D.t 0 i ∧
      ∀ j, j ≠ i → ‖B.l‖ ≤ ‖D.t 0 i-D.t 0 j‖ := by
  let P := (g-1).map (algebraMap ℚ L)
  have roots : P.roots = Finset.univ.val.map (D.t 0) := by
    simpa [P] using D.roots 0
  let T := Finset.univ.erase i
  let s := T.val.map (D.t 0)
  have sep (r) (hr : r ∈ s) : D.R < ‖D.t 0 i-r‖ := by
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hr
    exact D.sep _ _ (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1.symm
  have mem (r) (hr : r ∈ s) : D.t 0 i - r ∈ ℚ⟮u⟯ := by
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hr
    exact sub_mem (D.center_mem _) (D.center_mem _)
  have field : (P.leadingCoeff * (s.map (fun r => D.t 0 i-r)).prod)⁻¹ ∈ ℚ⟮u⟯ := by
    apply inv_mem
    apply mul_mem
    · unfold P
      rw [leadingCoeff_map_of_injective (algebraMap ℚ L).injective]
      exact IntermediateField.algebraMap_mem _ _
    · unfold s
      rw [Multiset.map_map]
      change ∏ j ∈ T, (D.t 0 i-D.t 0 j) ∈ ℚ⟮u⟯
      exact prod_mem (fun j _ => sub_mem (D.center_mem _) (D.center_mem _))
  have fac (a) : u^a.val-1 = P.leadingCoeff * (D.t a i-D.t 0 i) *
      (s.map (fun r => D.t a i-r)).prod := by
    have e := (IsAlgClosed.splits P).eval_eq_prod_roots (D.t a i)
    rw [roots,Multiset.map_map] at e
    change P.eval _ = P.leadingCoeff * ∏ j, (D.t a i-D.t 0 j) at e
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),←mul_assoc] at e
    rw [show P.eval (D.t a i) = u^a.val-1 by
      unfold P; rw [eval_map_algebraMap,map_sub,D.gt,map_one]] at e
    unfold s; rw [Multiset.map_map]
    exact e
  obtain ⟨B,hc,far⟩ := curve_branch_of_product pu _ _ s D.R sep
    (fun a => D.near a i) fac field mem
  exact ⟨B,hc,fun j ne => far _ (Multiset.mem_map.mpr ⟨j,
    Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩),rfl⟩)⟩

theorem SevenGrid.move (pu : IsPrimitiveRoot u 7) (deg : g.natDegree = 7)
    (r : Fin 6) (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(r.val+1)) (iso : ∀ x, ‖σ x‖ = ‖x‖)
    (a : Fin 7) (i : I) :
    σ (D.t a i) = D.t (rotateInput r a) (i.map (exponentMul r)) := by
  have mem : σ (D.t a i) ∈
      (g.map (algebraMap ℚ L) - C (u^(rotateInput r a).val)).roots := by
    apply mem_roots'.mpr
    constructor
    · intro z
      have d := congrArg natDegree z
      rw [natDegree_sub_C,natDegree_map,natDegree_zero,deg] at d
      omega
    · rw [IsRoot,eval_sub,eval_map_algebraMap,aeval_algHom_apply,D.gt,map_pow,su,eval_C,
        curve_rotate_input pu,sub_self]
  rw [D.roots] at mem
  obtain ⟨j,_,e⟩ := Multiset.mem_map.mp mem
  have cent : σ (D.t 0 i) = D.t 0 (i.map (exponentMul r)) := by
    cases i with
    | none => rw [Option.map_none,D.rational,σ.commutes]
    | some i => rw [Option.map_some,D.center,D.center,curve_centers_rotate pu D.A r σ su]
  have n : ‖σ (D.t a i) - D.t 0 (i.map (exponentMul r))‖ ≤ D.R := by
    rw [←cent,←map_sub,iso]
    exact D.near a i
  have jn := D.near (rotateInput r a) j
  rw [e,norm_sub_rev] at jn
  have je : j = i.map (exponentMul r) := by
    by_contra diff
    exact (D.sep _ _ diff).not_ge ((curve_ultra _ (σ (D.t a i)) _).trans (max_le jn n))
  rw [←je,e]

end
end A066023.Parametric
