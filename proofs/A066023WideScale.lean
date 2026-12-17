import A066023WideOrder

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

theorem wide_scale_coeff (P : L[X]) (c l : L) (j : ℕ) :
    (curveScale P c l).coeff j = (curveScale P c 1).coeff j * l^j := by
  have aux (Q : L[X]) : (Q.comp (C l*X)).coeff j = Q.coeff j*l^j := by
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ => rw [add_comp,coeff_add,coeff_add,hP,hQ,add_mul]
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
        coeff_C_mul,coeff_C_mul,←map_pow,coeff_C_mul,coeff_X_pow]
      split <;> simp_all
  have eq : curveScale P c l = (curveScale P c 1).comp (C l*X) := by
    rw [curveScale,curveScale,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,map_one,one_mul]
  rw [eq,aux]

theorem wide_integral_order {x y : ℝ} (px : 0 < x) (py : 0 < y) (sy : y < 1)
    {m : ℕ} (pm : 0 < m) (lm : m ≤ 5)
    {a b : ℤ} (ea : x^7 = y^a) (eb : x^m = y^b) :
    ∃ t : ℤ, x = y^t := by
  have eq : a * (m:ℤ) = b * 7 := by
    apply zpow_right_injective₀ py sy.ne
    change y^(a * (m:ℤ)) = y^(b*7)
    rw [zpow_mul,zpow_mul,←ea,←eb,zpow_natCast,show (7:ℤ) = ((7:ℕ):ℤ) by rfl,
      zpow_natCast,←pow_mul,←pow_mul,Nat.mul_comm]
  have div : 7 ∣ a := by interval_cases m <;> norm_num at eq <;> omega
  obtain ⟨t,rfl⟩ := div
  refine ⟨t,(pow_left_inj₀ px.le (zpow_pos py t).le (by decide : (7:ℕ) ≠ 0)).mp ?_⟩
  rw [ea,mul_comm,zpow_mul]
  norm_cast

variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}

theorem WideData.integral_radius (M : DiskModel D.basePoly (D.c i) l)
    (ln : l ≠ 0) (size : ‖M.coeff‖ = ‖u-1‖)
    (ev : aeval (D.c i+l) g = u)
    (deg : (M.poly.map curveRed).natDegree = 7) :
    ∃ t : ℤ, ‖l‖ = ‖u-1‖^t := by
  let K := ℚ⟮u⟯
  let x := D.c i + l
  have lm : l ∈ K⟮x⟯ := by
    have cm : D.c i ∈ K := curve_centers_mem D.A i u
    have cm' : D.c i ∈ K⟮x⟯ := (K⟮x⟯).algebraMap_mem ⟨_,cm⟩
    have e := sub_mem (IntermediateField.mem_adjoin_simple_self K x) cm'
    simpa only [x,add_sub_cancel_left] using e
  obtain ⟨m,pm,sm,t,et⟩ := D.relative_order D.pu ev lm ln
  have top := leadingCoeff_ne_zero.mpr M.nz
  unfold leadingCoeff at top
  rw [deg,coeff_map,Ne,curveRed_zero] at top
  have eq := congrArg (fun Q : L[X] => ‖Q.coeff 7‖) M.scaled
  simp only [coeff_C_mul,coeff_map,norm_mul,size,
    le_antisymm (curveIn_bound _) (le_of_not_gt top),mul_one] at eq
  rw [wide_scale_coeff,norm_mul,norm_pow] at eq
  have nz := left_ne_zero_of_mul (eq.trans_ne (curve_pi_pos D.pu).ne')
  obtain ⟨a,ha⟩ := curve_field_order D.pu
    (curve_scale_mem g (curve_centers_mem D.A i u) (one_mem _) 7) (norm_ne_zero_iff.mp nz)
  have seven : ‖l‖^7 = ‖u-1‖^(1-a : ℤ) := by
    rw [zpow_sub₀ (curve_pi_pos D.pu).ne',zpow_one,←ha,eq_div_iff nz,mul_comm]
    exact eq
  exact wide_integral_order (norm_pos_iff.mpr ln) (curve_pi_pos D.pu)
    (curve_pi_small D.pu) pm sm seven et

end
end A066023.Parametric
