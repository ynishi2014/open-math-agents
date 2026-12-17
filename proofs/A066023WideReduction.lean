import A066023WideWeight

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u c l : L} {P : L[X]}

theorem wide_one (pu : IsPrimitiveRoot u 7) (M : DiskModel (P-1) c l)
    (e : M.coeff = u-1) (x : CurveO) (value : P.eval (c+l*curveIn x) = u) :
    M.poly.eval x = 1 := by
  have m := M.eval x
  rw [eval_sub,value,eval_one,e] at m
  apply curveIn_inj
  rw [map_one]
  exact mul_left_cancel₀ (sub_ne_zero.mpr (pu.ne_one (by decide))) (m.symm.trans (mul_one _).symm)

theorem wide_first_seventh (pu : IsPrimitiveRoot u 7) (M : DiskModel (P-1) c l)
    (e : M.coeff = u-1) (x : CurveO) (value : P.eval (c+l*curveIn x) = u) :
    ∃ Q : CurveO[X], curveScale (P^7-1) c l = C ((u-1)^7) * Q.map curveIn ∧
      Q.map curveRed = (M.poly.map curveRed)^7 - M.poly.map curveRed := by
  obtain ⟨Q,w,link,r,_⟩ := wide_seventh pu M (by rw [e])
  have at1 := wide_one pu M e x value
  have atx : Q.eval x = 0 := by
    have eq := congrArg (Polynomial.eval (curveIn x)) link
    simp only [curveScale,eval_comp,eval_sub,eval_pow,eval_one,eval_mul,eval_C,eval_add,
      eval_X,value,pu.pow_eq_one,sub_self,eval_map,eval₂_at_apply] at eq
    apply curveIn_inj
    rw [map_zero]
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero 7 M.nonzero)
  have a := congrArg (Polynomial.eval (curveRed x)) r
  simp only [eval_add,eval_pow,eval_mul,eval_C,eval_map,eval₂_at_apply,atx,at1,map_zero,
    map_one,one_pow,mul_one] at a
  have ew := eq_neg_of_add_eq_zero_left ((add_comm w 1).trans a.symm)
  refine ⟨Q,by rwa [e] at link,?_⟩
  rw [r,ew,map_neg,map_one,neg_mul,one_mul]
  exact (sub_eq_add_neg _ _).symm

variable {g h : ℚ[X]} {D : WideData g h u}

theorem WideData.first_divides (M : DiskModel D.basePoly c l)
    (N : DiskModel (h.map (algebraMap ℚ L)-1) c l)
    (ln : l ≠ 0) (e : M.coeff = u-1) (f : N.coeff = u-1)
    (x : CurveO) (gx : aeval (c+l*curveIn x) g = u) (gy : aeval (c+l) g = 1) (hy : aeval (c+l) h = u) :
    (M.poly.map curveRed)^7-M.poly.map curveRed ∣
      (N.poly.map curveRed)^7-N.poly.map curveRed := by
  obtain ⟨A,a,ra⟩ := wide_first_seventh D.pu M e x (by rwa [eval_map_algebraMap])
  obtain ⟨B,b,rb⟩ := wide_first_seventh D.pu N f 1
    (by rwa [map_one,mul_one,eval_map_algebraMap])
  rw [←ra,←rb]
  by_cases nb : B.map curveRed = 0
  · rw [nb]; exact dvd_zero _
  have pos : 0 < (M.poly.map curveRed).natDegree := by
    by_contra! hn
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    have ev : (M.poly.map curveRed).eval 1 = 0 := by
      have a := M.eval 1
      change (g.map (algebraMap ℚ L)-1).eval _ = _ at a
      rw [map_one,mul_one,eval_sub,eval_map_algebraMap,eval_one] at a
      have z := sub_eq_zero.mpr gy
      rw [z] at a
      have v := (mul_eq_zero.mp a.symm).resolve_left M.nonzero
      rw [←map_one curveRed,eval_map,eval₂_at_apply,show M.poly.eval 1 = 0 from
        curveIn_inj (v.trans (map_zero _).symm),map_zero]
    rw [eq,eval_C] at ev
    exact M.nz (eq.trans (by rw [ev,C_0]))
  have na : A.map curveRed ≠ 0 := by
    intro z
    rw [z] at ra
    have d := congrArg natDegree (sub_eq_zero.mp ra.symm)
    rw [natDegree_pow] at d
    omega
  have dv := Polynomial.map_dvd (algebraMap ℚ L) D.dv
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_one] at dv
  have nw := pow_ne_zero 7 (sub_ne_zero.mpr (D.pu.ne_one (by decide)))
  exact wide_red_divides ln dv (WideData.output_pow_ne (D := D)) nw nw na nb a b


end
end A066023.Parametric
