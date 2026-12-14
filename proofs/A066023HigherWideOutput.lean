import A066023HigherNorms

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherGrid.diff_ne (D : HigherGrid g h u) (q : ℕ) : h-g^q ≠ 0 := by
  intro z
  have e := congrArg (aeval (D.c 0)) z
  rw [map_sub,map_pow,(D.center _).1,one_pow,(D.center _).2,map_zero] at e
  exact (curve_primitive_pow D.pu 0).ne_one (by decide) (sub_eq_zero.mp e)

set_option maxHeartbeats 500000 in
theorem HigherCluster.wide_zero (zero : D.v = 0) (pair : B.group.card = 2) (kz : B.k = 0)
    (q : ℕ) (hq : q ≤ 2) :
    7 ≤ (B.wide ((h-g^q).map (algebraMap ℚ L)).roots).card := by
  obtain ⟨N,nh,many⟩ := B.output_large zero
  obtain ⟨G⟩ := disk_models D.base_ne B.origin B.outer B.outer_ne
  have cg := (B.outer_pair zero pair kz G).2
  have pp := curve_pi_pos D.pu
  have ps := curve_pi_small D.pu
  have gn : 1 ≤ ‖G.coeff‖ := by
    rw [cg]; exact one_le_inv₀ (pow_pos pp _) |>.mpr (pow_le_one₀ pp.le ps.le)
  have hn : 1 < ‖N.coeff‖ :=
    lt_of_lt_of_le ((one_lt_inv₀ (pow_pos pp _)).mpr (pow_lt_one₀ pp.le ps (by decide))) nh
  have less : ‖G.coeff^q‖ < ‖N.coeff‖ := by
    rw [norm_pow,cg,inv_pow,←pow_mul]
    exact (inv_lt_inv₀ (pow_pos pp _) (pow_pos pp _) |>.mpr
      (pow_right_strictAnti₀ pp ps (by omega : 2*q < 6))).trans_le nh
  have ng : ‖G.coeff⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ gn
  have nn : ‖N.coeff⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hn
  have rat : ‖G.coeff^q/N.coeff‖ < 1 := by
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr N.nonzero),one_mul]; exact less
  let P := G.poly+C (curveInt _ ng)
  let V := N.poly+C (curveInt _ nn.le)-C (curveInt _ rat.le)*P^q
  have red : V.map curveRed = N.poly.map curveRed := by
    unfold V
    rw [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,
      Polynomial.map_C,(curveRed_zero (curveInt _ nn.le)).mpr nn,
      (curveRed_zero (curveInt _ rat.le)).mpr rat,C_0,
      zero_mul,add_zero,sub_zero]
  have eq : curveScale ((h-g^q).map (algebraMap ℚ L)) B.origin B.outer =
      C N.coeff * V.map curveIn := by
    have g0 : curveScale (g.map (algebraMap ℚ L)) B.origin B.outer = C G.coeff*P.map curveIn := by
      unfold P
      rw [Polynomial.map_add,Polynomial.map_C,curveInt_val,mul_add,←G.scaled,←map_mul,
        mul_inv_cancel₀ G.nonzero,C_1,curveScale,HigherData.basePoly,curveScale,sub_comp,
        one_comp,sub_add_cancel]
    have h0 : curveScale (h.map (algebraMap ℚ L)) B.origin B.outer =
        C N.coeff*(N.poly+C (curveInt _ nn.le)).map curveIn := by
      rw [Polynomial.map_add,Polynomial.map_C,curveInt_val,mul_add,←N.scaled,←map_mul,
        mul_inv_cancel₀ N.nonzero,C_1,curveScale,HigherCluster.H,curveScale,Polynomial.map_sub,
        Polynomial.map_one,sub_comp,one_comp,sub_add_cancel]
    unfold V
    rw [Polynomial.map_sub,Polynomial.map_pow,curveScale,sub_comp,pow_comp,←curveScale,←curveScale,
      h0,g0,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,curveInt_val,
      mul_sub,←mul_assoc,←map_mul,mul_div_cancel₀ _ N.nonzero,mul_pow,map_pow]
  obtain ⟨T⟩ := disk_models
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (D.diff_ne q))
    B.origin B.outer B.outer_ne
  have e := (T.counts N.nonzero (by rw [red]; exact N.nz) eq).2 0
  rw [red,N.inside,map_zero,mul_zero,add_zero] at e
  exact many.trans_eq e

end
end A066023.Parametric
