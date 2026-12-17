import A066023WideDivisor
import A066023WideRadius

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

private def tailPolynomial (Y : CurveO[X]) :=
  1+3*Y+5*Y^2+5*Y^3+3*Y^4+Y^5

private theorem tail_map {S : Type*} [CommRing S] (f : CurveO →+* S) (Y : CurveO[X]) :
    (tailPolynomial Y).map f =
      1+3*Y.map f+5*Y.map f^2+5*Y.map f^3+3*Y.map f^4+Y.map f^5 := by
  simp [tailPolynomial]

variable {u c l : L} {P : L[X]}

/-- Normalize a seventh-power difference at the first radius.
The two possible reductions distinguish equal and strictly larger norms. -/
theorem wide_seventh (pu : IsPrimitiveRoot u 7)
    (M : DiskModel (P-1) c l) (size : ‖u-1‖ ≤ ‖M.coeff‖) :
    ∃ (Q : CurveO[X]) (w : CurveResidue),
      curveScale (P^7-1) c l = C (M.coeff^7) * Q.map curveIn ∧
      Q.map curveRed = (M.poly.map curveRed)^7 + C w * M.poly.map curveRed ∧
      (w = 0 ↔ ‖u-1‖ < ‖M.coeff‖) := by
  let k := M.coeff
  have kn : k ≠ 0 := M.nonzero
  have e : curveScale P c l = 1 + C k * M.poly.map curveIn := by
    rw [←show curveScale (P-1) c l = C k*M.poly.map curveIn from M.scaled]
    rw [curveScale,curveScale,sub_comp,one_comp]; ring
  have toggle : ‖(7:L)/k^6‖ < 1 ↔ ‖u-1‖ < ‖k‖ := by
    rw [norm_div,norm_pow,div_lt_iff₀ (pow_pos (norm_pos_iff.mpr kn) _),one_mul,
      curve_norm_seven,←curve_pi_norm pu]
    exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide)
  have bound : ‖(7:L)/k^6‖ ≤ 1 := by
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr kn) _),one_mul,
      curve_norm_seven,←curve_pi_norm pu]
    exact pow_le_pow_left₀ (norm_nonneg _) size _
  by_cases kl : ‖k‖ < 1
  · let d := curveInt _ bound
    let m := curveInt k kl.le
    let Y := C m * M.poly
    let Q := M.poly^7 + C d * M.poly * tailPolynomial Y
    refine ⟨Q,curveRed d,?_,?_,(curveRed_zero d).trans toggle⟩
    · unfold Q
      rw [curveScale,sub_comp,pow_comp,one_comp,←curveScale,e,Polynomial.map_add,
        Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,tail_map]
      unfold Y d m
      simp only [Polynomial.map_mul,Polynomial.map_C,curveInt_val]
      have ratio : C ((7:L)/k^6)*(C k)^6 = (7:L[X]) := by
        rw [←map_pow,←map_mul,div_mul_cancel₀ _ (pow_ne_zero 6 kn),map_ofNat]
      change _ = C (k^7) * _
      rw [map_pow]
      linear_combination -(C k)*(M.poly.map curveIn)*
        (1+3*(C k*M.poly.map curveIn)+5*(C k*M.poly.map curveIn)^2+
          5*(C k*M.poly.map curveIn)^3+3*(C k*M.poly.map curveIn)^4+
          (C k*M.poly.map curveIn)^5)*ratio
    · have my : Y.map curveRed = 0 := by
        unfold Y
        rw [Polynomial.map_mul,Polynomial.map_C,(curveRed_zero m).mpr kl,C_0,zero_mul]
      unfold Q
      rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_mul,
        Polynomial.map_C,tail_map,my]
      simp
  · have lb := not_lt.mp kl
    let d := curveInt (k⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ lb)
    let Q := (M.poly+C d)^7-(C d)^7
    refine ⟨Q,0,?_,?_,iff_of_true rfl ((curve_pi_small pu).trans_le lb)⟩
    · unfold Q
      rw [curveScale,sub_comp,pow_comp,one_comp,←curveScale,e,Polynomial.map_sub,
        Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_C]
      change _ = C (k^7)*((M.poly.map curveIn + C k⁻¹)^7-(C k⁻¹)^7)
      rw [map_pow,mul_sub,←mul_pow,←mul_pow,mul_add,←map_mul,mul_inv_cancel₀ kn,map_one]
      ring
    · unfold Q
      rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_pow,
        add_pow_char,C_0,zero_mul,add_zero,add_sub_cancel_right]


end
end A066023.Parametric
