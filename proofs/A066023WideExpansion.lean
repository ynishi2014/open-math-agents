import A066023WideScale

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L}

structure WideExpansion (D : WideData g h u) (i : Fin 6) (l : L) where
  field : l ∈ ℚ⟮u⟯
  P : CurveO[X]
  link : curveScale D.basePoly (D.c i) l = C (u-1)*P.map curveIn
  a : CurveO
  unit : curveRed a ≠ 0
  mem : curveIn a ∈ ℚ⟮u⟯
  Q : CurveO[X]
  deg : Q.natDegree ≤ 11
  kill : Q.coeff 7 = 0
  eq : P = C a * X^7 + C (curveUniform D.pu)*Q

theorem WideData.expansion {D : WideData g h u} {i : Fin 6}
    (M : DiskModel D.basePoly (D.c i) l) (size : ‖M.coeff‖ = ‖u-1‖)
    (lm : l ∈ ℚ⟮u⟯) (pure : M.poly.map curveRed = C ((M.poly.map curveRed).coeff 7)*X^7) :
    Nonempty (WideExpansion D i l) := by
  have pn := sub_ne_zero.mpr (D.pu.ne_one (by decide))
  have norm : ‖M.coeff/(u-1)‖ = 1 := by
    rw [norm_div,size,div_self (norm_ne_zero_iff.mpr pn)]
  let b := curveInt _ norm.le
  let P := C b * M.poly
  have link : curveScale D.basePoly (D.c i) l = C (u-1)*P.map curveIn := by
    unfold P
    rw [M.scaled,Polynomial.map_mul,Polynomial.map_C,←mul_assoc,←map_mul,
      show curveIn b = _ from curveInt_val _ _,mul_div_cancel₀ _ pn]
  have mem (j) : curveIn (P.coeff j) ∈ ℚ⟮u⟯ := by
    have h := curve_scale_mem g (curve_centers_mem D.A i u) lm j
    rw [link,coeff_C_mul,coeff_map] at h
    simpa only [mul_div_cancel_left₀ _ pn] using div_mem h
      (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _))
  let a := P.coeff 7
  let A := C a * X^7
  have same : P.map curveRed = A.map curveRed := by
    unfold A a P
    rw [coeff_C_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,map_mul,map_mul]
    rw [pure,coeff_map,mul_assoc]
  have an : curveRed a ≠ 0 := by
    intro e
    have z : P.map curveRed ≠ 0 := by
      unfold P; rw [Polynomial.map_mul,Polynomial.map_C]
      exact mul_ne_zero (C_ne_zero.mpr ((curveO_unit (x := b) norm).map curveRed).ne_zero) M.nz
    apply z
    rw [same,show A = C a * X^7 from rfl,Polynomial.map_mul,Polynomial.map_C,e,C_0,zero_mul]
  have dvd : C (curveUniform D.pu) ∣ P-A := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro j
    rw [curveO_dvd,curveUniform_val]
    apply curve_field_gap D.pu
    · unfold A a
      rw [coeff_sub,coeff_C_mul (X^7),coeff_X_pow,map_sub,map_mul]
      apply sub_mem (mem _)
      apply mul_mem (mem _)
      split <;> simp
    · rw [←curveRed_zero,←coeff_map,Polynomial.map_sub,same,sub_self,coeff_zero]
  obtain ⟨Q,eq⟩ := dvd
  have deg : P.natDegree ≤ 11 := by
    have e := congrArg natDegree link
    rw [natDegree_C_mul pn,natDegree_map_eq_of_injective curveIn_inj,curveScale,
      natDegree_comp,WideData.basePoly,←C_1,natDegree_sub_C,natDegree_map] at e
    have ub : (C (D.c i)+C l*X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simpa using natDegree_C_mul_le l X)
    rw [←e]
    exact (Nat.mul_le_mul D.hi ub).trans (by decide)
  refine ⟨⟨lm,P,link,a,an,mem _,Q,?_,?_,by change P=A+_; rw [←eq]; abel⟩⟩
  · rw [←natDegree_C_mul (curveUniform_ne D.pu),←eq]
    exact (natDegree_sub_le ..).trans (max_le deg
      ((natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; decide)))
  · have e := congrArg (fun T : CurveO[X] => T.coeff 7) eq
    simp only [A,a,coeff_sub,coeff_C_mul,coeff_X_pow,if_true,mul_one,sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (curveUniform_ne D.pu)

variable {D : WideData g h u} {i : Fin 6}

theorem WideData.pure_expansion (M : DiskModel D.basePoly (D.c i) l)
    (ln : l ≠ 0) (size : ‖M.coeff‖ = ‖u-1‖)
    (ev : aeval (D.c i+l) g = u)
    (der : derivative (M.poly.map curveRed) = 0) :
    ∃ r : L, r ≠ 0 ∧ ‖r‖ = ‖l‖ ∧ Nonempty (WideExpansion D i r) := by
  obtain ⟨_,_,deg,pure⟩ := D.pure_disk M der
  obtain ⟨t,et⟩ := D.integral_radius M ln size ev deg
  let r := (u-1)^t
  have rm : r ∈ ℚ⟮u⟯ := zpow_mem
    (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _)) _
  have re : ‖r‖ = ‖l‖ := (norm_zpow _ _).trans et.symm
  have rn : r ≠ 0 := norm_ne_zero_iff.mp (re.trans_ne (norm_ne_zero_iff.mpr ln))
  obtain ⟨N⟩ := disk_models D.base_ne (D.c i) r rn
  have eq : ‖N.coeff‖ = ‖M.coeff‖ := by rw [N.norm,M.norm,re]
  refine ⟨r,rn,re,WideData.expansion N (eq.trans size) rm ?_⟩
  ext j
  rw [coeff_C_mul,coeff_X_pow]
  split
  · rename_i e; subst j; simp
  · rename_i ne
    rw [mul_zero,coeff_map,curveRed_zero]
    have sm : ‖curveIn (M.poly.coeff j)‖ < 1 := by
      rw [←curveRed_zero,←coeff_map,pure,coeff_C_mul,coeff_X_pow,if_neg ne,mul_zero]
    have unit : ‖curveIn (N.poly.coeff j)‖ = ‖curveIn (M.poly.coeff j)‖ := by
      apply mul_left_cancel₀ (norm_ne_zero_iff.mpr M.nonzero)
      conv_lhs => rw [←eq]
      rw [←norm_mul,←norm_mul,←coeff_map,←coeff_C_mul,←coeff_map,←coeff_C_mul,
        ←N.scaled,←M.scaled,wide_scale_coeff,wide_scale_coeff _ _ l,norm_mul,
        norm_mul,norm_pow,norm_pow,re]
    exact unit.trans_lt sm

end
end A066023.Parametric
