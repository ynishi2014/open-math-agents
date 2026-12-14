import A066023CurveDiskModel

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {c l : L} {P : L[X]} (M : DiskModel P c l)

theorem curve_scale_sub (P : L[X]) (c l k : L) :
    curveScale (P-C k) c l = curveScale P c l-C k := by
  rw [curveScale,curveScale,sub_comp,C_comp]

private theorem small_multiple {a b : L} {U V : CurveO[X]}
    (nz : U.map curveRed ≠ 0)
    (same : C a * U.map curveIn = C b * V.map curveIn) : ‖a‖ ≤ ‖b‖ := by
  by_contra! less
  apply nz
  ext i
  rw [coeff_map,coeff_zero,curveRed_zero]
  have e := congrArg (fun T : L[X] => ‖T.coeff i‖) same
  simp only [coeff_C_mul,coeff_map,norm_mul] at e
  by_contra! hi
  exact less.not_ge ((le_mul_of_one_le_right (norm_nonneg a) hi).trans (e.le.trans
    (mul_le_of_le_one_right (norm_nonneg b) (curveIn_bound _))))

theorem DiskModel.identify {k : L} {Q : CurveO[X]} (kn : k ≠ 0)
    (nz : Q.map curveRed ≠ 0) (e : curveScale P c l = C k * Q.map curveIn) :
    ‖k‖ = ‖M.coeff‖ ∧ ∃ r : CurveResidue, r ≠ 0 ∧
      Q.map curveRed = C r * M.poly.map curveRed := by
  have link := M.scaled.symm.trans e
  have eq := le_antisymm (small_multiple nz link.symm) (small_multiple M.nz link)
  have norm : ‖M.coeff/k‖ = 1 := by rw [norm_div,←eq,div_self (norm_ne_zero_iff.mpr kn)]
  let d := curveInt _ norm.le
  have rep : Q = C d * M.poly := by
    apply Polynomial.map_injective curveIn curveIn_inj
    rw [Polynomial.map_mul,Polynomial.map_C]
    apply mul_left_cancel₀ (C_ne_zero.mpr kn)
    rw [←link,←mul_assoc,←map_mul,show curveIn d = M.coeff/k from rfl,mul_div_cancel₀ _ kn]
  refine ⟨eq,curveRed d,((curveO_unit (x := d) norm).map curveRed).ne_zero,?_⟩
  rw [rep,Polynomial.map_mul,Polynomial.map_C]

include M in
theorem DiskModel.counts {k : L} {Q : CurveO[X]} (kn : k ≠ 0)
    (nz : Q.map curveRed ≠ 0) (e : curveScale P c l = C k * Q.map curveIn) :
    (Q.map curveRed).natDegree = (insideRoots P.roots c ‖l‖).card ∧
    ∀ x : CurveO, rootMultiplicity (curveRed x) (Q.map curveRed) =
      (curveOpen P.roots (c+l*curveIn x) ‖l‖).card := by
  obtain ⟨_,r,nr,eq⟩ := M.identify kn nz e
  rw [eq] at nz ⊢
  constructor
  · rw [natDegree_mul (C_ne_zero.mpr nr) M.nz,natDegree_C,zero_add,M.closed]
  · intro x
    rw [rootMultiplicity_mul nz,rootMultiplicity_C,zero_add,M.inside]

theorem DiskModel.small_shift {t : L} (lt : ‖t‖ < ‖M.coeff‖)
    (ln : l ≠ 0) (nz : P-C t ≠ 0) :
    (insideRoots (P-C t).roots c ‖l‖).card = (insideRoots P.roots c ‖l‖).card ∧
      ∀ x : CurveO, (curveOpen (P-C t).roots (c+l*curveIn x) ‖l‖).card =
        (curveOpen P.roots (c+l*curveIn x) ‖l‖).card := by
  have sm : ‖t/M.coeff‖ < 1 := by
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr M.nonzero),one_mul]; exact lt
  let d := curveInt _ sm.le
  let Q := M.poly-C d
  have qr : Q.map curveRed = M.poly.map curveRed := by
    unfold Q
    rw [Polynomial.map_sub,Polynomial.map_C,(curveRed_zero d).mpr sm,C_0,sub_zero]
  have eq : curveScale (P-C t) c l = C M.coeff * Q.map curveIn := by
    unfold Q
    rw [curve_scale_sub,M.scaled,Polynomial.map_sub,Polynomial.map_C,mul_sub,←map_mul,
      show curveIn d = _ from curveInt_val _ _,mul_div_cancel₀ _ M.nonzero]
  obtain ⟨N⟩ := disk_models nz c l ln
  have e := N.counts M.nonzero (show Q.map curveRed ≠ 0 by rw [qr]; exact M.nz) eq
  rw [qr,M.closed] at e
  exact ⟨e.1.symm,fun x => (e.2 x).symm.trans (M.inside x)⟩

end
end A066023.Parametric
