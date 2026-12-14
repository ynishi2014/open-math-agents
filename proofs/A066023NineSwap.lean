import A066023NineTriple

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven

local notation "K" => CurveResidue

theorem HigherCluster.swap (pair : B.group.card = 2) {i j : Fin 6} (hi : i ∈ B.group)
    (hj : j ∈ B.group) (ne : i ≠ j) :
    exponentMul 5 i = j := by
  obtain ⟨s,hs⟩ := exponent_transitive i j
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu s)
  have move (l) : σ (D.t 0 l) = D.t 0 (exponentMul s l) := by
    rw [D.at_zero,D.at_zero,HigherData.c,curve_centers_rotate D.pu D.A s σ su]
  have mem : exponentMul s j ∈ B.group := by
    apply B.mem.mpr
    refine (curve_ultra _ (D.t 0 j) _).trans (max_le ?_ (B.mem.mp hj))
    rw [←move,show D.t 0 j = σ (D.t 0 i) by rw [move,hs],←map_sub,iso,move,hs]
    exact (curve_ultra (D.t 0 j) B.origin (D.t 0 i)).trans
      (max_le (B.mem.mp hj) (by rw [norm_sub_rev]; exact B.mem.mp hi))
  have inv : exponentMul s j = i := by
    by_contra h
    have diff : j ≠ exponentMul s j := fun e => ne (exponent_injective s i j (hs.trans e))
    exact (by omega : ¬ 2 < B.group.card) (Finset.two_lt_card_iff.mpr
      ⟨i,j,_,hi,hj,mem,ne,Ne.symm h,diff⟩)
  have eq := (by decide : ∀ s i j, i ≠ j → exponentMul s i = j → exponentMul s j = i →
    s = 5) s i j ne hs inv
  exact eq ▸ hs

theorem HigherCluster.pair_deriv (M : B.Model) (pair : B.group.card = 2)
    {i j : Fin 6} (hi : i ∈ B.group) (hj : j ∈ B.group) (ne : i ≠ j) :
    let P := (B.input M).map curveRed
    ((derivative P).eval (curveRed (B.point hi 0)))^2 =
      ((derivative P).eval (curveRed (B.point hj 0)))^2 := by
  intro P
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu 5)
  let x (l) := aeval (D.t 0 l) (derivative g)
  have move : σ (x i) = x j := by
    unfold x
    rw [←aeval_algHom_apply,D.at_zero,D.at_zero,HigherData.c,
      curve_centers_rotate D.pu D.A 5 σ su,B.swap pair hi hj ne]
  let f (y) := (derivative (B.input M)).eval y
  have val (l) (hl : l ∈ B.group) : curveIn (f (B.point hl 0)) = M.coeff⁻¹*B.scale*x l := by
    unfold f
    rw [B.derivative_rep (B.input_eval M),B.point_eval]
  unfold P
  rw [derivative_map,eval_map,eval₂_at_apply,eval_map,eval₂_at_apply]
  change curveRed (f (B.point hi 0)) ^ 2 = curveRed (f (B.point hj 0)) ^ 2
  by_cases z : x i = 0
  · have eq : f (B.point hi 0) = f (B.point hj 0) := by
      apply curveIn_inj; rw [val,val,←move,z,map_zero]
    rw [eq]
  have mem : x i ∈ ℚ⟮u⟯ := curve_aeval_field (D.center_mem _) _
  obtain ⟨k,hk⟩ := curve_field_order D.pu mem z
  have rot := curve_rotate_order D.pu mem k hk 5 σ su iso
  let w := curveInt _ rot.le
  have eq : f (B.point hj 0) = w*f (B.point hi 0) := by
    apply curveIn_inj
    unfold w
    rw [map_mul,curveInt_val,val,val,move,mul_left_comm,div_mul_cancel₀ _ z]
  have sq : (diskIndex 5 ^ k)^2 = 1 := by
    rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,
      show diskIndex 5 ^ 2 = 1 by decide,one_zpow]
  rw [eq,map_mul,mul_pow,show curveRed w = algebraMap F K (diskIndex 5 ^ k) from rot.red,
    ←map_pow (algebraMap F K),sq,map_one,one_mul]

end
end A066023.Parametric
