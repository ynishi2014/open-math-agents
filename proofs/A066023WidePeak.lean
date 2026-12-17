import A066023WideOpening

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {P : L[X]} {c s r t : L}

theorem wide_peak (N : DiskModel P c r) {d : ℕ} (deg : (N.poly.map curveRed).natDegree = d) :
    ‖(curveScale P c r).coeff d‖ = ‖N.coeff‖ := by
  have z : (N.poly.map curveRed).coeff d ≠ 0 := by rw [←deg]; exact leadingCoeff_ne_zero.mpr N.nz
  rw [coeff_map,Ne,curveRed_zero] at z
  rw [N.scaled,coeff_C_mul,coeff_map,norm_mul,le_antisymm (curveIn_bound _) (le_of_not_gt z),mul_one]

theorem wide_at_le (N : DiskModel P c r) (i : ℕ) :
    ‖(curveScale P c r).coeff i‖ ≤ ‖N.coeff‖ := by
  rw [N.scaled,coeff_C_mul,coeff_map,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (curveIn_bound _)

theorem wide_at_scale (P : L[X]) (c s t : L) (i : ℕ) :
    ‖(curveScale P c (s*t)).coeff i‖ = ‖(curveScale P c s).coeff i‖*‖t‖^i := by
  rw [wide_scale_coeff P c (s*t),wide_scale_coeff P c s,mul_pow,←mul_assoc,norm_mul,norm_pow]

theorem wide_at_model (M : DiskModel P c s) (t : L) (i : ℕ) :
    ‖(curveScale P c (s*t)).coeff i‖ = ‖M.coeff‖*(‖curveIn (M.poly.coeff i)‖*‖t‖^i) := by
  rw [wide_at_scale,M.scaled,coeff_C_mul,coeff_map,norm_mul,mul_assoc]

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (E : WideOpening B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideOpening.no_residual :
    (insideRoots D.extra B.origin ‖E.radius‖).card = 0 := by
  obtain ⟨N,nm⟩ := B.rational D.J D.nz
  have rep : B.Rep D.J N.coeff⁻¹ N.poly := by
    intro x; rw [←eval_map_algebraMap,N.eval,inv_mul_cancel_left₀ N.nonzero]
  have shape : (N.poly.map curveRed).natDegree = 0 := by
    rw [N.closed,B.inside _ le_rfl]; exact E.empty
  have bnd : D.J.natDegree*B.group.card < 6*(B.group.card-1+1) := by
    have a : D.J.natDegree ≤ 5 := by have := D.degree; have := D.hi; omega
    have two : 2 ≤ B.group.card := B.two
    have := Nat.mul_le_mul_right B.group.card a
    omega
  obtain ⟨M⟩ := disk_models ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr D.nz)
    B.origin E.radius E.ne
  rw [←M.closed]
  by_contra! ne
  let d := (M.poly.map curveRed).natDegree
  have small : ‖curveIn (N.poly.coeff d)‖ ≤ ‖u-1‖ :=
    wide_vanish_norm D.pu (B.coeff_mem rep (inv_mem nm) _) (by
      rw [←coeff_map]; exact coeff_eq_zero_of_natDegree_lt (shape.trans_lt (Nat.pos_of_ne_zero ne)))
  have lt := E.decay (by have two : 2 ≤ B.group.card := B.two; omega :
      B.group.card-1+1 = B.group.card) small (B.growth rep bnd d)
  have eq := wide_peak M (d := d) rfl
  have le := (wide_at_le M 0).trans_eq eq.symm
  rw [WideOpening.radius,wide_at_scale _ _ _ _ 0,pow_zero,mul_one,wide_peak N shape,
    wide_at_model] at le
  exact le.not_gt (mul_lt_of_lt_one_right (norm_pos_iff.mpr N.nonzero) lt)

theorem WideOpening.base_count (N : DiskModel D.basePoly B.origin E.radius) :
    (N.poly.map curveRed).natDegree = B.group.card := by
  rw [N.closed,D.roots,insideRoots,Multiset.filter_add,Multiset.card_add,←insideRoots,
    ←insideRoots,E.no_residual,add_zero,B.inside _ E.lower.le,←B.outer_gap _ E.lower.le E.upper]
  rw [insideRoots,Multiset.filter_map,Multiset.card_map]
  rfl

theorem WideOpening.base_size (M : B.Model) (N : DiskModel D.basePoly B.origin E.radius) :
    ‖N.coeff‖ = ‖M.coeff‖*‖E.t‖^B.group.card := by
  have d := B.degree M
  rw [E.empty,add_zero] at d
  rw [←wide_peak N (E.base_count N),WideOpening.radius,wide_at_scale,wide_peak M d]


end
end A066023.Parametric
