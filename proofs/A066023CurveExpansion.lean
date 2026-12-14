import A066023CurveFirstVariation

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u c l : L} {g h : ℚ[X]}

theorem curve_scale_mem (g : ℚ[X]) (cm : c ∈ ℚ⟮u⟯) (lm : l ∈ ℚ⟮u⟯) (i : ℕ) :
    (curveScale (g.map (algebraMap ℚ L)-1) c l).coeff i ∈ ℚ⟮u⟯ := by
  let K := ℚ⟮u⟯
  let d : K := ⟨c,cm⟩
  let b : K := ⟨l,lm⟩
  let R := (g.map (algebraMap ℚ K)-1).comp (C d+C b*X)
  have eq : R.map K.val.toRingHom = curveScale (g.map (algebraMap ℚ L)-1) c l := by
    have base : K.val.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ L :=
      RingHom.ext (fun q => K.val.commutes q)
    unfold R curveScale
    rw [map_comp,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_map,base,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
      Polynomial.map_C]
    rfl
  rw [←eq,coeff_map]; exact (R.coeff i).property

structure CurveExpansion (pu : IsPrimitiveRoot u 7) (g : ℚ[X]) (c l : L) where
  a : CurveO
  unit : curveRed a ≠ 0
  Q : CurveO[X]
  deg : Q.natDegree ≤ 9
  kill : Q.coeff 7 = 0
  zero : Q.eval 0 = 0
  eq : ∀ z : CurveO, aeval (c+l*curveIn z) g-1 =
    (u-1)*curveIn (a*z^7+curveUniform pu*Q.eval z)

theorem HigherData.expansion {D : HigherData g h u} {i : Fin 6}
    (M : DiskModel D.basePoly (D.c i) l) (size : ‖M.coeff‖ = ‖u-1‖)
    (lm : l ∈ ℚ⟮u⟯) (pure : M.poly.map curveRed = C ((M.poly.map curveRed).coeff 7)*X^7) :
    Nonempty (CurveExpansion D.pu g (D.c i) l) := by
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
  have deg : P.natDegree ≤ 9 := by
    have e := congrArg natDegree link
    rw [natDegree_C_mul pn,natDegree_map_eq_of_injective curveIn_inj,curveScale,
      natDegree_comp,HigherData.basePoly,←C_1,natDegree_sub_C,natDegree_map] at e
    have ub : (C (D.c i)+C l*X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simpa using natDegree_C_mul_le l X)
    rw [←e]
    exact (Nat.mul_le_mul D.hi ub).trans (by decide)
  have ev (z : CurveO) : aeval (D.c i+l*curveIn z) g-1 =
      (u-1)*curveIn (a*z^7+curveUniform D.pu*Q.eval z) := by
    have e := congrArg (eval (curveIn z)) link
    rw [curveScale,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,HigherData.basePoly,
      eval_sub,eval_map_algebraMap,eval_one,eval_mul,eval_C,eval_map,eval₂_at_apply,
      show P = A+C (curveUniform D.pu)*Q by rw [←eq]; abel] at e
    simpa only [A,eval_add,eval_mul,eval_C,eval_pow,eval_X] using e
  refine ⟨⟨a,an,Q,?_,?_,?_,ev⟩⟩
  · rw [←natDegree_C_mul (curveUniform_ne D.pu),←eq]
    exact (natDegree_sub_le ..).trans (max_le deg
      ((natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; decide)))
  · have e := congrArg (fun T : CurveO[X] => T.coeff 7) eq
    simp only [A,a,coeff_sub,coeff_C_mul,coeff_X_pow,if_true,mul_one,sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (curveUniform_ne D.pu)
  · have e := ev 0
    simp only [map_zero,mul_zero,add_zero,(D.center i).1,sub_self,
      zero_pow (by decide : (7:ℕ) ≠ 0),zero_add] at e
    have z := (mul_eq_zero.mp e.symm).resolve_left pn
    exact (mul_eq_zero.mp (curveIn_inj (z.trans (map_zero curveIn).symm))).resolve_left
      (curveUniform_ne D.pu)

end
end A066023.Parametric
