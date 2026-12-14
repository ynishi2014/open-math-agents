import A066023CurveSingle

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u : L}

def curveUniform (pu : IsPrimitiveRoot u 7) : CurveO :=
  curveInt (u-1) (curve_pi_small pu).le

theorem curveUniform_val (pu : IsPrimitiveRoot u 7) : curveIn (curveUniform pu) = u-1 := rfl

theorem curveUniform_ne (pu : IsPrimitiveRoot u 7) : curveUniform pu ≠ 0 := by
  intro h
  have e := curve_pi_pos pu
  rw [←curveUniform_val pu,h,map_zero,norm_zero] at e
  exact lt_irrefl _ e

theorem curveUniform_red (pu : IsPrimitiveRoot u 7) : curveRed (curveUniform pu) = 0 :=
  (curveRed_zero _).mpr (curve_pi_small pu)

private theorem curve_seventh_shift (pu : IsPrimitiveRoot u 7) (z : CurveO) :
    ∃ B : CurveO[X], X^7-C (z^7) = (X-C z)^7 + C (curveUniform pu)^2 * B := by
  have dvs : curveUniform pu ^ 2 ∣ (7:CurveO) := by
    rw [curveO_dvd,map_ofNat,map_pow,curveUniform_val,norm_pow,curve_norm_seven,
      ←curve_pi_norm pu]
    exact pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le (by decide)
  obtain ⟨b,hb⟩ := dvs
  refine ⟨C b*(X^6*C z-3*X^5*C z^2+5*X^4*C z^3-5*X^3*C z^4+3*X^2*C z^5-X*C z^6),?_⟩
  rw [←mul_assoc,←map_pow,←map_mul,←hb,map_ofNat,map_pow]; ring

/-- After subtracting the seventh power, a fiber with n+1 distinct
lifts of the same residue imposes n+1 conditions modulo the uniformizer. -/
theorem curve_fiber_variation (pu : IsPrimitiveRoot u 7) {n : ℕ} (hn : n ≤ 3)
    (z : CurveO) (t : Fin n → CurveO) (inj : Function.Injective t)
    (diff : ∀ i, t i ≠ z) (near : ∀ i, curveUniform pu ∣ t i-z)
    (a : CurveO) (Q : CurveO[X])
    (same : ∀ i, a*(t i)^7+curveUniform pu*Q.eval (t i) =
      a*z^7+curveUniform pu*Q.eval z) :
    (X-C (curveRed z))^(n+1) ∣ Q.map curveRed - C (curveRed (Q.eval z)) := by
  let p := curveUniform pu
  let Z : CurveO[X] := X-C z
  let T : CurveO[X] := ∏ i, (X-C (t i))
  have fac (s : Finset (Fin n)) :
      C p ∣ Z^s.card - ∏ i ∈ s, (X-C (t i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,pow_succ']
      have id : Z-(X-C (t i)) = C (t i-z) := by unfold Z; rw [map_sub]; ring
      rw [show ∀ x y : CurveO[X], Z*x-(X-C (t i))*y =
        Z*(x-y)+(Z-(X-C (t i)))*y by intros; ring,id]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left (map_dvd C (near i)) _)
  obtain ⟨V,v⟩ := show C p ∣ Z^3-T*Z^(3-n) by
    have h : C p ∣ Z^n-T := by simpa [T] using fac Finset.univ
    simpa only [sub_mul,←pow_add,Nat.add_sub_of_le hn] using dvd_mul_of_dvd_left h (Z^(3-n))
  obtain ⟨B,hB⟩ := curve_seventh_shift pu z
  let U := Q-C (Q.eval z) + C p*C a*(Z*V^2+B)
  have root (i) : U.eval (t i) = 0 := by
    have tz : T.eval (t i) = 0 := by
      unfold T; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have e := congrArg (eval (t i)) v
    simp only [eval_sub,eval_pow,eval_mul,tz,zero_mul,sub_zero,eval_C] at e
    have h := congrArg (eval (t i)) hB
    change eval (t i) (X^7-C (z^7)) = eval (t i) (Z^7+C p^2*B) at h
    simp only [eval_sub,eval_pow,eval_X,eval_C,eval_add,eval_mul] at h
    rw [show ∀ x : CurveO, x^7 = x*(x^3)^2 by intro x; ring] at h
    rw [show (Z.eval (t i))^7 = (Z.eval (t i))*((Z.eval (t i))^3)^2 by ring,e] at h
    apply mul_left_cancel₀ (curveUniform_ne pu)
    change p*U.eval (t i) = p*0
    unfold U
    simp only [eval_add,eval_sub,eval_mul,eval_C,eval_pow]
    have s : a*(t i)^7+p*Q.eval (t i) = a*z^7+p*Q.eval z := same i
    linear_combination s-a*h
  have uz : U.eval z = 0 := by
    have e := congrArg (eval z) hB
    simp only [eval_sub,eval_pow,eval_X,eval_C,eval_add,eval_mul,sub_self,
      zero_pow (by decide : (7:ℕ) ≠ 0),zero_add] at e
    have bz := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 (curveUniform_ne pu))
    simp [U,Z,bz]
  have mon : (Z*T).Monic := (monic_X_sub_C z).mul
    (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _))
  have dv : Z*T ∣ U := by
    apply (Polynomial.map_dvd_map curveIn curveIn_inj mon).mp
    have ev (x) (hx : U.eval x = 0) : X-C (curveIn x) ∣ U.map curveIn := by
      apply dvd_iff_isRoot.mpr
      rw [IsRoot,eval_map,eval₂_at_apply,hx,map_zero]
    unfold Z T
    simp only [Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C]
    apply IsCoprime.mul_dvd
    · apply IsCoprime.prod_right
      intro i _
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun eq => diff i (curveIn_inj eq.symm))))
    · exact ev _ uz
    · exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (curveIn_inj.comp inj))
        (fun i => ev _ (root i))
  have red (i) : curveRed (t i) = curveRed z := by
    obtain ⟨b,h⟩ := near i
    rw [←sub_eq_zero,←map_sub,h,map_mul,curveUniform_red,zero_mul]
  have r := Polynomial.map_dvd curveRed dv
  simp only [Z,T,U,p,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_prod,curveUniform_red,C_0,zero_mul,add_zero,red,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_succ'] at r
  exact r

end
end A066023.Parametric
