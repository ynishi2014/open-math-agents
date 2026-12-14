import A066023CurveSeven

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

/-- The valuation ring is taken in the ambient algebraic closure. -/
abbrev CurveO := ↥(Valued.v (R := L)).valuationSubring

abbrev curveIn : CurveO →+* L := (Valued.v (R := L)).valuationSubring.subtype

theorem curveIn_inj : Function.Injective curveIn := Subtype.val_injective

theorem curveIn_bound (x : CurveO) : ‖curveIn x‖ ≤ 1 := x.property

def curveInt (x : L) (hx : ‖x‖ ≤ 1) : CurveO := ⟨x,hx⟩

theorem curveInt_val (x : L) (h : ‖x‖ ≤ 1) : curveIn (curveInt x h) = x := rfl

theorem curveO_unit {x : CurveO} (hx : ‖curveIn x‖ = 1) : IsUnit x := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [Valuation.mem_maximalIdeal_iff]
  exact not_lt.mpr (show 1 ≤ ‖curveIn x‖ from hx.ge)

theorem curveO_dvd {x y : CurveO} : x ∣ y ↔ ‖curveIn y‖ ≤ ‖curveIn x‖ := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (curveIn_bound _)
  · intro h
    by_cases z : curveIn x = 0
    · rw [z,norm_zero,norm_le_zero_iff] at h
      have eq : y = 0 := curveIn_inj (h.trans (map_zero _).symm)
      rw [eq]; exact dvd_zero _
    have hb : ‖curveIn y / curveIn x‖ ≤ 1 := by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr z),one_mul]; exact h
    refine ⟨curveInt _ hb,curveIn_inj ?_⟩
    rw [map_mul,curveInt_val,mul_div_cancel₀ _ z]

abbrev CurveResidue := IsLocalRing.ResidueField CurveO
abbrev curveRed := IsLocalRing.residue CurveO

theorem curveRed_zero (x : CurveO) : curveRed x = 0 ↔ ‖curveIn x‖ < 1 := by
  rw [curveRed,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  rfl

abbrev CurveModSeven := CurveO ⧸ Ideal.span ({7} : Set CurveO)
abbrev curveMod : CurveO →+* CurveModSeven := Ideal.Quotient.mk _

theorem curveMod_zero (x : CurveO) : curveMod x = 0 ↔ ‖curveIn x‖ ≤ (7:ℝ)⁻¹ := by
  rw [curveMod,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,curveO_dvd,
    map_ofNat,curve_norm_seven]

instance curveMod_nontrivial : Nontrivial CurveModSeven := by
  refine ⟨curveMod 1,0,?_⟩
  rw [Ne,curveMod_zero,map_one,norm_one]
  norm_num

instance curveMod_char : CharP CurveModSeven 7 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr
  rw [←map_natCast curveMod,curveMod_zero,map_natCast]
  norm_num [curve_norm_seven]

instance curveRed_char : CharP CurveResidue 7 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr
  rw [←map_natCast curveRed,curveRed_zero,map_natCast]
  norm_num [curve_norm_seven]

theorem curveMod_pow {x y : CurveO} {u : L} (pu : IsPrimitiveRoot u 7)
    (hx : ‖curveIn x - curveIn y‖ ≤ ‖u-1‖) : curveMod x ^ 7 = curveMod y ^ 7 := by
  apply sub_eq_zero.mp
  rw [←sub_pow_char,←map_sub,←map_pow,curveMod_zero,map_pow,map_sub,norm_pow,←curve_pi_norm pu]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 7).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le (by decide))

end
end A066023.Parametric
