import A066023SevenCount

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "S" => CurveModSeven
variable {u : L}

private theorem determinant_kills {R : Type*} [CommRing R]
    {a b c d x y : R} (e : a*x+b*y = 0) (f : c*x+d*y = 0)
    (unit : IsUnit x ∨ IsUnit y) : a*d-b*c = 0 := by
  rcases unit with hx|hy
  · apply hx.mul_left_inj.mp
    rw [zero_mul]
    linear_combination d*e-b*f
  · apply hy.mul_left_inj.mp
    rw [zero_mul]
    linear_combination a*f-c*e

private theorem difference_obstruction {R : Type*} [CommRing R] (t : R)
    (unit : IsUnit t) (n4 : (t-1)^4 ≠ 0) (n5 : (t-1)^5 ≠ 0)
    (nil : (t-1)^6 = 0) (twelve : IsUnit (12:R))
    (a b c d e : R) (good : IsUnit d ∨ IsUnit e)
    (inv : Bool)
    (row : ∀ j : Fin 5,
      let i : R := (j.val:R)+1
      a+b*i+c*i^2 = (∑ l ∈ Finset.range (j.val+1),t^l) *
        (if inv then d*i^2+e*i else d+e*i)) : False := by
  have h0 := row 0
  have h1 := row 1
  have h2 := row 2
  have h3 := row 3
  have h4 := row 4
  cases inv <;> norm_num [Finset.sum_range_succ] at h0 h1 h2 h3 h4
  · let x := t-1
    have r1 : (t*x^2)*d+(t*x^2+3*t^2*x)*e = 0 := by
      unfold x
      linear_combination h0-3*h1+3*h2-h3
    have r2 : (t^2*x^2)*d+(2*t^2*x^2+3*t^3*x)*e = 0 := by
      unfold x
      linear_combination h1-3*h2+3*h3-h4
    have zero := determinant_kills r1 r2 good
    apply n4
    apply (unit.pow 3).mul_right_inj.mp
    unfold x at zero
    linear_combination zero
  · let x := t-1
    have r1 : (t*x^2+9*t^2*x+6*t^3)*d+(t*x^2+3*t^2*x)*e = 0 := by
      unfold x
      linear_combination h0-3*h1+3*h2-h3
    have r2 : (4*t^2*x^2+15*t^3*x+6*t^4)*d+(2*t^2*x^2+3*t^3*x)*e = 0 := by
      unfold x
      linear_combination h1-3*h2+3*h3-h4
    have zero := determinant_kills r1 r2 good
    unfold x at zero
    have det : t^3*(t-1)^2*(-2*(t-1)^2-6*t*(t-1)-12*t^2) = 0 := by
      linear_combination zero
    apply n5
    apply (twelve.mul (unit.pow 5)).mul_right_inj.mp
    linear_combination -(t-1)^3 * det - (2*t^3*(t-1)+6*t^4)*nil

def curveOrbit (z : Fin 6 → F) : Prop :=
  ∃ m n : F, n ≠ 0 ∧
     ((∀ i, z i = m+n*diskIndex i) ∨ (∀ i, z i*diskIndex i = m*diskIndex i+n))

theorem seven_row_obstruction (pu : IsPrimitiveRoot u 7)
    {z : Fin 6 → F} (shape : curveOrbit z)
    (a b c d e : S) (good : IsUnit d ∨ IsUnit e)
    (row : ∀ i, let x := algebraMap F S (z i); a+b*x+c*x^2 = curveMod (curveKappa pu i)*(d+e*x)) : False := by
  obtain ⟨m,n,nz,form⟩ := shape
  let M := algebraMap F S m
  let N := algebraMap F S n
  have unit : IsUnit N := (isUnit_iff_ne_zero.mpr nz).map _
  have : IsLocalRing S := .of_surjective' curveMod Ideal.Quotient.mk_surjective
  have good' : IsUnit (d+e*M) ∨ IsUnit (e*N) := by
    rcases good with h|h
    · have sum : IsUnit ((d+e*M)+ -(e*M)) := by simpa using h
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add sum with hd|he
      · exact Or.inl hd
      · exact Or.inr ((isUnit_of_mul_isUnit_left (show IsUnit (e*M) from by simpa only [neg_neg] using he.neg)).mul unit)
    · exact Or.inr (h.mul unit)
  let t := curveMod (curveRoot pu)
  have tu : IsUnit t := (curveO_unit (x := curveRoot pu) (by
    change ‖u‖ = 1
    exact (pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : 7 ≠ 0)).mp
      (by rw [←norm_pow,pu.pow_eq_one,norm_one,one_pow]))).map _
  have tw : IsUnit (12:S) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by decide : (12:F) ≠ 0)).map (algebraMap F S)
  have no := difference_obstruction t tu ((curve_nil_index pu 4).not.mpr (by decide))
    ((curve_nil_index pu 5).not.mpr (by decide)) ((curve_nil_index pu 6).mpr le_rfl) tw
  let A := a+b*M+c*M^2
  let B := b*N+2*c*M*N
  let C' := c*N^2
  have ev (i) : curveMod (curveKappa pu i) =
      ∑ l ∈ Finset.range (i.val+1), t^l := by simp [curveKappa,t]
  rcases form with f|f
  · apply no A B C' _ _ good' false
    intro j
    let i : Fin 6 := ⟨j.val,by omega⟩
    have h := row i
    have r : algebraMap F S (z i) = M+N*((j.val:S)+1) := by
      simp [f,M,N,diskIndex,i]
    dsimp only at h ⊢
    rw [r,ev] at h
    simp only [Bool.false_eq_true,if_false]
    change a+b*(M+N*((j.val:S)+1))+c*(M+N*((j.val:S)+1))^2 =
      (∑ l ∈ Finset.range (j.val+1),t^l)*_ at h
    unfold A B C'
    linear_combination h
  · apply no C' B A _ _ good' true
    intro j
    let i : Fin 6 := ⟨j.val,by omega⟩
    let X₀ := algebraMap F S (z i)
    let Y := (j.val:S)+1
    let K := ∑ l ∈ Finset.range (j.val+1),t^l
    have x : X₀*Y = M*Y+N := by
      simpa [X₀,Y,M,N,diskIndex,i] using congrArg (algebraMap F S) (f i)
    have h : a+b*X₀+c*X₀^2=K*(d+e*X₀) := by
      simpa only [ev] using row i
    change C'+B*Y+A*Y^2=K*((d+e*M)*Y^2+(e*N)*Y)
    unfold A B C'
    linear_combination Y^2*h - (b*Y+c*(X₀*Y+M*Y+N)-K*e*Y)*x

end
end A066023.Parametric
