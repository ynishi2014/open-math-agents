import A066023WideCharacter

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

theorem WideCluster.k_lt : B.k < B.group.card := by
  have := D.residual_bound B.main ‖B.scale‖
  have h : 2 ≤ B.group.card := B.two
  unfold WideCluster.k WideCluster.group at *
  omega

theorem WideCluster.main_point : B.point B.main_mem 0 = 1 := by
  apply curveIn_inj
  rw [B.point_val,WideCluster.coord,D.at_zero,B.start,div_self B.scale_ne,map_one]

theorem WideCluster.top_size (M : B.Model) (i : ℕ) (nz : (M.poly.map curveRed).coeff i ≠ 0) :
    ‖(curveScale D.basePoly B.origin B.scale).coeff i‖ = ‖M.coeff‖ := by
  rw [coeff_map,Ne,curveRed_zero] at nz
  rw [M.scaled,coeff_C_mul,coeff_map,norm_mul,le_antisymm (curveIn_bound _) (le_of_not_gt nz),mul_one]

theorem WideCluster.top_ne (M : B.Model) :
    (M.poly.map curveRed).coeff (B.group.card+B.k) ≠ 0 := by
  rw [←B.degree M]; exact leadingCoeff_ne_zero.mpr M.nz

theorem WideCluster.monic :
    ∃ M : B.Model, M.coeff ∈ ℚ⟮u⟯ ∧ (M.poly.map curveRed).coeff (B.group.card+B.k) = 1 := by
  obtain ⟨N⟩ := B.model
  have eq := B.top_size N _ (B.top_ne N)
  obtain ⟨M,e⟩ := wide_move N D.base_ne B.scale_ne (r := B.scale) rfl
    (z := B.origin) (by simp) eq.symm
  refine ⟨M,e.symm ▸ curve_scale_mem g B.origin_mem B.field _,?_⟩
  have a := e
  rw [M.scaled,coeff_C_mul,coeff_map] at a
  have v := mul_left_cancel₀ M.nonzero (a.symm.trans (mul_one _).symm)
  rw [coeff_map,curveIn_inj (v.trans (map_one curveIn).symm),map_one]

theorem WideCluster.input_order (M : B.Model) : ∃ t : ℤ, ‖M.coeff‖ = ‖u-1‖^t := by
  have eq := B.top_size M _ (B.top_ne M)
  rw [←eq]
  exact curve_field_order D.pu (curve_scale_mem g B.origin_mem B.field _)
    (norm_ne_zero_iff.mp (eq.symm ▸ norm_ne_zero_iff.mpr M.nonzero))

theorem WideCluster.weight (M : B.Model) {n t : ℤ} (ord : ‖B.scale‖ = ‖u-1‖^n)
    (ordM : ‖M.coeff‖ = ‖u-1‖^t) (top : Bool)
    (ch : ∀ i ∈ B.group, diskIndex i^n = higherCharacter top i)
    (i : ℕ) (nz : (M.poly.map curveRed).coeff i ≠ 0) :
    higherCharacter top (wideGenerator B.group.card)^i = diskIndex (wideGenerator B.group.card)^t := by
  let s := wideGenerator B.group.card
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu s)
  rw [←ch _ B.generator]
  exact wide_weight (P := g) D.pu B.origin_mem B.field B.scale_ne ord s σ su iso
    (B.fixed _ B.generator σ su) i t ((B.top_size M i nz).trans ordM)

theorem WideCluster.unit_k (M : B.Model) (unit : ‖M.coeff‖ = 1) : B.k = 0 := by
  obtain ⟨n,ord⟩ := curve_field_order D.pu B.field B.scale_ne
  obtain ⟨top,ch⟩ := B.character ord
  have a := B.weight M ord (t := 0) (by rwa [zpow_zero]) top ch _ (B.top_ne M)
  rw [zpow_zero] at a
  have res := wide_distinct B.size top (i := B.group.card+B.k) (j := 0) (by rw [pow_zero]; exact a)
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt B.k_lt,Nat.zero_mod] at res
  exact res

theorem WideCluster.input_shape (M : B.Model) (one : (M.poly.map curveRed).coeff (B.group.card+B.k) = 1) :
    (B.input M).map curveRed = X^(B.group.card+B.k)-X^B.k+C (curveRed (B.mu M)) := by
  obtain ⟨n,ord⟩ := curve_field_order D.pu B.field B.scale_ne
  obtain ⟨top,ch⟩ := B.character ord
  obtain ⟨t,ordM⟩ := B.input_order M
  have w := B.weight M ord ordM top ch
  have v : (M.poly.map curveRed).eval 1 = 0 := by
    rw [←map_one curveRed,←B.main_point,eval_map,eval₂_at_apply,B.vanish M,map_zero]
  have wt (i) (nz : (M.poly.map curveRed).coeff i ≠ 0) : i%B.group.card = B.k := by
    have a := wide_distinct B.size top ((w _ nz).trans (w _ (B.top_ne M)).symm)
    rwa [Nat.add_mod_left,Nat.mod_eq_of_lt B.k_lt] at a
  rw [WideCluster.input,Polynomial.map_add,Polynomial.map_C,
    wide_shape ((Nat.zero_le _).trans_lt B.k_lt) B.k_lt (B.degree M) v wt,one,C_1,one_mul]


end
end A066023.Parametric
