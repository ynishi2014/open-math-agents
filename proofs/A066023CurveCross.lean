import A066023CurveRows

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

local notation "F" => ZMod 7
local notation "R" => CurveModSeven

private theorem cross_identity {T : Type*} [CommRing T]
    (x y z t a b c d A B C D : T)
    (e1 : A+x*B = a*(C+x*D)) (e2 : A+y*B = b*(C+y*D))
    (e3 : A+z*B = c*(C+z*D)) (e4 : A+t*B = d*(C+t*D)) :
    D * ((a-b)*(c-d)*((x-z)*(y-t)) - (a-c)*(b-d)*((x-y)*(z-t))) = 0 := by
  linear_combination
    -(y*(c-d)-z*(b-d)+t*(b-c))*e1 +
      (x*(c-d)-z*(a-d)+t*(a-c))*e2 -
      (x*(b-d)-y*(a-d)+t*(a-b))*e3 +
      (x*(b-c)-y*(a-c)+z*(a-b))*e4

private theorem cross_nonzero {u : L} (pu : IsPrimitiveRoot u 7) (a b : F) (nb : b ≠ 0) :
    let k := fun i => curveMod (curveKappa pu i)
    (k 0-k 1)*(k 2-k 3)*algebraMap F R a -
      (k 0-k 2)*(k 1-k 3)*algebraMap F R b ≠ 0 := by
  let P : F[X] := X^4 * C a - (X^3 + 2*X^4 + X^5)*C b
  have deg : P.natDegree < 6 := by
    apply Nat.lt_succ_of_le
    unfold P
    compute_degree
  have coeff : P.coeff 5 = -b := by
    unfold P
    rw [coeff_sub,coeff_mul_C,coeff_mul_C]
    norm_num [coeff_X_pow,show (2 : F[X]) = C 2 from (map_ofNat C 2).symm,coeff_C_mul]
  intro k e
  have vanish : aeval (curveMod (curveRoot pu)) P = 0 := by
    have diff (i : Fin 6) : curveMod (curveKappa pu i) =
        ∑ j ∈ Finset.range (i.val+1), (curveMod (curveRoot pu))^j := by
      simp [curveKappa]
    simp only [k,diff,Fin.val_zero,Fin.val_one,show (2 : Fin 6).val = 2 by rfl,
      show (3 : Fin 6).val = 3 by rfl,Finset.sum_range_succ,Finset.sum_range_zero] at e
    simp only [P,map_sub,map_mul,map_pow,map_add,map_ofNat,aeval_C,aeval_X]
    linear_combination e
  have zero := curve_mod_faithful pu P deg vanish
  rw [zero,coeff_zero] at coeff
  exact nb (neg_eq_zero.mp coeff.symm)

/-- For v=2 the coefficient class 5 modulo seven gives a fractional
linear relation. Four consecutive labels violate its cross-ratio identity. -/
theorem curve_no_square_row {u : L} (pu : IsPrimitiveRoot u 7)
    {P V : R[X]} (dp : P.natDegree = 12) (unit : IsUnit P.leadingCoeff)
    (dv : V.natDegree ≤ 17) (z : Fin 6 → F) (inj : Function.Injective z)
    (div : ∀ i, X^7-C (algebraMap F R (z i)) ∣ V-C (curveMod (curveKappa pu i))*P) :
    False := by
  have row (i) : V.coeff 5 + algebraMap F R (z i)*V.coeff 12 =
      curveMod (curveKappa pu i)*(P.coeff 5+algebraMap F R (z i)*P.leadingCoeff) := by
    have e := curve_row (show P.natDegree < 14 by omega) (show V.natDegree < 21 by omega)
      (div i) 5 (by decide)
    rw [show 5+7 = 12 by rfl,coeff_eq_zero_of_natDegree_lt
      (by omega : V.natDegree < 5+14),mul_zero,add_zero] at e
    rw [show P.coeff 12 = P.leadingCoeff from dp ▸ coeff_natDegree] at e
    exact e
  have cross := cross_identity _ _ _ _ _ _ _ _ _ _ _ _ (row 0) (row 1) (row 2) (row 3)
  have no := cross_nonzero pu ((z 0-z 2)*(z 1-z 3)) ((z 0-z 1)*(z 2-z 3))
    (mul_ne_zero (sub_ne_zero.mpr (inj.ne (by decide))) (sub_ne_zero.mpr (inj.ne (by decide))))
  simp only [map_mul,map_sub] at no
  apply no
  apply unit.mul_right_inj.mp
  rw [mul_zero]
  exact cross

end
end A066023.Parametric
