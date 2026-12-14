import A066023HigherTripleShape

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven

def higherShift (r : F) (P : CurveO[X]) := P.comp (X+C (r.val:CurveO))

theorem higher_shift_map {R : Type} [CommRing R] [Algebra F R] (f : CurveO →+* R)
    (r : F) (P : CurveO[X]) :
    (higherShift r P).map f = (P.map f).comp (X+C (algebraMap F R r)) := by
  rw [higherShift,map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
    map_natCast,←map_natCast (algebraMap F R),ZMod.natCast_zmod_val]

theorem higher_shift_degree {R : Type} [CommRing R] (P : R[X]) (r : R) :
    (P.comp (X+C r)).natDegree ≤ P.natDegree :=
  natDegree_comp_le.trans (by
    simpa only [mul_one] using Nat.mul_le_mul_left P.natDegree (show (X+C r).natDegree ≤ 1 by compute_degree))

theorem HigherCluster.shift_coeff {P : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep P m V) (r : F) (i : ℕ) :
    ∃ y ∈ ℚ⟮u⟯, curveIn ((higherShift r V).coeff i) = m*y := by
  let c := B.origin+B.scale*(r.val:L)
  let R := curveScale (P.map (algebraMap ℚ L)) c B.scale
  have cm : c ∈ ℚ⟮u⟯ := add_mem B.origin_mem (mul_mem B.field (natCast_mem _ _))
  have mem : R.coeff i ∈ ℚ⟮u⟯ := by
    have h := curve_scale_mem (P+1) cm B.field i
    rw [Polynomial.map_add,Polynomial.map_one,add_sub_cancel_right] at h
    exact h
  refine ⟨_,mem,?_⟩
  have e : (higherShift r V).map curveIn = C m*R := by
    unfold higherShift R c
    rw [map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_natCast,B.link rep,
      C_mul_comp,curveScale,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,curveScale,
      map_add,map_mul]
    congr 2
    ring
  rw [←coeff_map,e,coeff_C_mul]

theorem HigherCluster.shift_gap {P : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep P m V) (r : F) {j : ℕ}
    (unit : curveRed ((higherShift r V).coeff j) ≠ 0) (i : ℕ)
    (sm : curveRed ((higherShift r V).coeff i) = 0) :
    curveUniform D.pu ∣ (higherShift r V).coeff i := by
  rw [Ne,curveRed_zero] at unit
  rw [curveRed_zero] at sm
  have u1 := le_antisymm (curveIn_bound _) (le_of_not_gt unit)
  obtain ⟨a,am,ea⟩ := B.shift_coeff rep r i
  obtain ⟨b,bm,eb⟩ := B.shift_coeff rep r j
  rw [eb] at u1
  have mn := left_ne_zero_of_mul (norm_ne_zero_iff.mp (u1.trans_ne one_ne_zero))
  have e : ‖a/b‖ = ‖m*a‖ := by
    rw [←mul_div_mul_left a b mn,norm_div,u1,div_one]
  rw [curveO_dvd,curveUniform_val,ea,←e]
  apply curve_field_gap D.pu (div_mem am bm)
  rwa [e,←ea]

theorem higher_shift_div {V P : S[X]} {z k : S} (r : S)
    (fr : r^7 = r) (dv : X^7-C z ∣ V-C k*P) :
    X^7-C (z-r) ∣ V.comp (X+C r)-C k*P.comp (X+C r) := by
  obtain ⟨Q,h⟩ := dv
  refine ⟨Q.comp (X+C r),?_⟩
  rw [←C_mul_comp,←sub_comp,h,mul_comp,sub_comp,pow_comp,X_comp,C_comp,add_pow_char,
    ←map_pow,fr,map_sub]
  ring

end
end A066023.Parametric
