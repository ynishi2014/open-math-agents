import A066023CurveThirty

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u l : L} {D : HigherData g h u}

private def tailPolynomial (Y : CurveO[X]) :=
  1+3*Y+5*Y^2+5*Y^3+3*Y^4+Y^5

private theorem tail_map {S : Type*} [CommRing S] (f : CurveO →+* S) (Y : CurveO[X]) :
    (tailPolynomial Y).map f =
      1+3*Y.map f+5*Y.map f^2+5*Y.map f^3+3*Y.map f^4+Y.map f^5 := by
  simp [tailPolynomial]

theorem HigherData.disk_fibers {i : Fin 6} (M : DiskModel D.basePoly (D.c i) l)
    (size : ‖M.coeff‖ = ‖u-1‖) (ln : l ≠ 0)
    (pos : 0 < (M.poly.map curveRed).natDegree) :
    ∃ w : CurveResidue, w ≠ 0 ∧
      (insideRoots D.allPoly.roots (D.c i) ‖l‖).card = 7*(M.poly.map curveRed).natDegree ∧
      ∀ x : CurveO, (curveOpen D.allPoly.roots (D.c i+l*curveIn x) ‖l‖).card =
        rootMultiplicity (curveRed x)
          ((M.poly.map curveRed)^7 + C w * (M.poly.map curveRed)) := by
  let k := M.coeff
  have kl : ‖k‖ < 1 := size.trans_lt (curve_pi_small D.pu)
  have kn : k ≠ 0 := M.nonzero
  have norm : ‖(7:L)/k^6‖ = 1 := by
    rw [norm_div,norm_pow,size,curve_pi_norm D.pu,curve_norm_seven,div_self (by norm_num)]
  let d := curveInt _ norm.le
  let m := curveInt k kl.le
  let Y := C m * M.poly
  let Q := M.poly^7 + C d * M.poly * tailPolynomial Y
  let R := M.poly.map curveRed
  have eq : curveScale D.allPoly (D.c i) l = C (k^7) * Q.map curveIn := by
    have e : curveScale (g.map (algebraMap ℚ L)) (D.c i) l = 1 + C k * M.poly.map curveIn := by
      rw [←show curveScale D.basePoly (D.c i) l = C k*M.poly.map curveIn from M.scaled]
      unfold HigherData.basePoly curveScale
      rw [sub_comp,one_comp]; ring
    unfold HigherData.allPoly Q
    rw [curveScale,sub_comp,pow_comp,one_comp,←curveScale,e,Polynomial.map_add,
      Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,tail_map]
    unfold Y d m
    simp only [Polynomial.map_mul,Polynomial.map_C,curveInt_val]
    have ratio : C ((7:L)/k^6)*(C k)^6 = (7:L[X]) := by
      rw [←map_pow,←map_mul,div_mul_cancel₀ _ (pow_ne_zero 6 kn),map_ofNat]
    rw [map_pow]
    linear_combination -(C k)*(M.poly.map curveIn)*
      (1+3*(C k*M.poly.map curveIn)+5*(C k*M.poly.map curveIn)^2+
        5*(C k*M.poly.map curveIn)^3+3*(C k*M.poly.map curveIn)^4+
        (C k*M.poly.map curveIn)^5)*ratio
  have my : Y.map curveRed = 0 := by
    unfold Y
    rw [Polynomial.map_mul,Polynomial.map_C,(curveRed_zero m).mpr kl,C_0,zero_mul]
  have red : Q.map curveRed = R^7 + C (curveRed d)*R := by
    unfold Q R
    rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,tail_map,my]
    simp
  have deg : (Q.map curveRed).natDegree = 7*R.natDegree := by
    rw [red,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
    exact (natDegree_C_mul_le ..).trans_lt
      (by rw [natDegree_pow]; change 0 < R.natDegree at pos; omega)
  have nz : Q.map curveRed ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at deg
    change 0 < R.natDegree at pos
    omega
  obtain ⟨N⟩ := disk_models D.all_ne (D.c i) l ln
  obtain ⟨closed,opened⟩ := N.counts (pow_ne_zero 7 kn) nz eq
  rw [red] at opened
  exact ⟨curveRed d,((curveO_unit (x := d) norm).map curveRed).ne_zero,
    closed.symm.trans deg,fun x => (opened x).symm⟩

end
end A066023.Parametric
