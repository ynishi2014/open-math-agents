import A066023CurveHigher

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {c l : L}

def curveScale (P : L[X]) (c l : L) := P.comp (C c+C l*X)

def curveMass (s : Multiset L) (c : L) (R : ℝ) :=
  (s.map (fun r => max R ‖c-r‖)).prod

structure DiskModel (P : L[X]) (c l : L) where
  coeff : L
  poly : CurveO[X]
  nonzero : coeff ≠ 0
  scaled : curveScale P c l = C coeff * poly.map curveIn
  norm : ‖coeff‖ = ‖P.leadingCoeff‖ * curveMass P.roots c ‖l‖
  nz : poly.map curveRed ≠ 0
  closed : (poly.map curveRed).natDegree = (insideRoots P.roots c ‖l‖).card
  inside : ∀ x : CurveO, rootMultiplicity (curveRed x) (poly.map curveRed) =
    (curveOpen P.roots (c+l*curveIn x) ‖l‖).card

private theorem disk_linear (c l r : L) (ln : l ≠ 0) :
    ∃ (k : L) (Q : CurveO[X]), k ≠ 0 ∧
      curveScale (X-C r) c l = C k * Q.map curveIn ∧
      ‖k‖ = max ‖l‖ ‖c-r‖ ∧ Q.map curveRed ≠ 0 ∧
      (Q.map curveRed).natDegree = (if ‖r-c‖ ≤ ‖l‖ then 1 else 0) ∧
      ∀ x : CurveO, rootMultiplicity (curveRed x) (Q.map curveRed) =
        if ‖r-(c+l*curveIn x)‖ < ‖l‖ then 1 else 0 := by
  have lp := norm_pos_iff.mpr ln
  by_cases near : ‖r-c‖ ≤ ‖l‖
  · let y := curveInt ((r-c)/l) (by rw [norm_div,div_le_iff₀ lp,one_mul]; exact near)
    refine ⟨l,X-C y,ln,?_,?_,?_,?_,?_⟩
    · simp only [curveScale,sub_comp,X_comp,C_comp,Polynomial.map_sub,
        Polynomial.map_X,Polynomial.map_C,y,curveInt_val,mul_sub,←map_mul,mul_div_cancel₀ _ ln,map_sub]
      ring
    · rw [norm_sub_rev c r,max_eq_left near]
    · rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]; exact X_sub_C_ne_zero _
    · rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,natDegree_X_sub_C,if_pos near]
    · intro x
      have e : curveRed y = curveRed x ↔ ‖r-(c+l*curveIn x)‖ < ‖l‖ := by
        rw [←sub_eq_zero,←map_sub,curveRed_zero,map_sub,show curveIn y = _ from
          curveInt_val _ _,show (r-c)/l-curveIn x = (r-(c+l*curveIn x))/l by field_simp; ring,norm_div,div_lt_iff₀ lp,one_mul]
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      split
      · rename_i eq; rw [e.mpr eq,rootMultiplicity_X_sub_C_self]
      · rename_i ne; exact rootMultiplicity_eq_zero (by simp [IsRoot,sub_eq_zero,Ne.symm (mt e.mp ne)])
  · have gt := lt_of_not_ge near
    have lt : ‖l‖ < ‖c-r‖ := by rwa [norm_sub_rev]
    have cr := lp.trans lt
    have sm : ‖l/(c-r)‖ < 1 := by rw [norm_div,div_lt_iff₀ cr,one_mul]; exact lt
    let y := curveInt _ sm.le
    have red : (1+C y*X).map curveRed = 1 := by
      rw [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
        (curveRed_zero y).mpr sm,C_0,zero_mul,add_zero]
    refine ⟨c-r,1+C y*X,norm_pos_iff.mp cr,?_,(max_eq_right lt.le).symm,
      by rw [red]; exact one_ne_zero,by rw [red,natDegree_one,if_neg near],?_⟩
    · simp only [curveScale,sub_comp,X_comp,C_comp,Polynomial.map_add,Polynomial.map_one,
        Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,y,curveInt_val,
        mul_add,mul_one,←mul_assoc]
      rw [←map_mul,mul_div_cancel₀ _ (norm_pos_iff.mp cr),map_sub]
      ring
    · intro x
      have far : ¬ ‖r-(c+l*curveIn x)‖ < ‖l‖ := by
        intro h
        apply gt.not_ge
        apply (curve_ultra _ (c+l*curveIn x) _).trans
        rw [add_sub_cancel_left,norm_mul]
        exact max_le h.le (mul_le_of_le_one_right lp.le (curveIn_bound _))
      rw [if_neg far,red]
      exact rootMultiplicity_eq_zero (by simp [IsRoot])

theorem disk_models {P : L[X]} (nz : P ≠ 0) (c l : L) (ln : l ≠ 0) :
    Nonempty (DiskModel P c l) := by
  have prod (s : Multiset L) :
      ∃ (k : L) (Q : CurveO[X]), k ≠ 0 ∧
        curveScale (s.map (fun r => X-C r)).prod c l = C k * Q.map curveIn ∧
        ‖k‖ = curveMass s c ‖l‖ ∧ Q.map curveRed ≠ 0 ∧
        (Q.map curveRed).natDegree = (insideRoots s c ‖l‖).card ∧
        ∀ x : CurveO, rootMultiplicity (curveRed x) (Q.map curveRed) =
          (curveOpen s (c+l*curveIn x) ‖l‖).card := by
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1,1,one_ne_zero,by simp [curveScale],by simp [curveMass],
        by simp,by simp [insideRoots],?_⟩
      intro x
      rw [Polynomial.map_one,rootMultiplicity_eq_zero (by simp [IsRoot])]
      rfl
    | @cons r s ih =>
      obtain ⟨a,U,na,eu,ha,nu,du,ou⟩ := disk_linear c l r ln
      obtain ⟨b,V,nb,ev,hb,nv,dv,ov⟩ := ih
      refine ⟨a*b,U*V,mul_ne_zero na nb,?_,?_,?_,?_,?_⟩
      · rw [Multiset.map_cons,Multiset.prod_cons,curveScale,mul_comp,
          ←curveScale,←curveScale,eu,ev,Polynomial.map_mul,map_mul]
        ring
      · rw [norm_mul,ha,hb]; simp [curveMass]
      · rw [Polynomial.map_mul]; exact mul_ne_zero nu nv
      · rw [Polynomial.map_mul,natDegree_mul nu nv,du,dv]
        by_cases h : ‖r-c‖ ≤ ‖l‖ <;> simp [h,insideRoots,add_comm]
      · intro x
        rw [Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero nu nv),ou,ov]
        generalize c+l*curveIn x = z
        by_cases h : ‖r-z‖ < ‖l‖ <;> simp [h,curveOpen,add_comm]
  obtain ⟨b,V,nb,ev,hb,nv,dv,ov⟩ := prod P.roots
  refine ⟨⟨P.leadingCoeff*b,V,mul_ne_zero (leadingCoeff_ne_zero.mpr nz) nb,?_,
    by rw [norm_mul,hb],nv,dv,ov⟩⟩
  have e := congrArg (fun Q => curveScale Q c l) (IsAlgClosed.splits P).eq_prod_roots
  change curveScale P c l = curveScale _ c l at e
  rw [e,curveScale,mul_comp,C_comp,←curveScale,ev,map_mul,mul_assoc]

variable {P : L[X]} (M : DiskModel P c l)

theorem DiskModel.eval (x : CurveO) :
    P.eval (c+l*curveIn x) = M.coeff * curveIn (M.poly.eval x) := by
  have e := congrArg (Polynomial.eval (curveIn x)) M.scaled
  simpa only [curveScale,eval_comp,eval_add,eval_mul,eval_X,eval_C,eval_map,eval₂_at_apply] using e

theorem DiskModel.bound (x : CurveO) : ‖P.eval (c+l*curveIn x)‖ ≤ ‖M.coeff‖ := by
  rw [M.eval,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (curveIn_bound _)

end
end A066023.Parametric
