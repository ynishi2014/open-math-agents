import A066023NineTranslate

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

local notation "K" => CurveResidue

theorem HigherCluster.no_zero_nine (pair : B.group.card = 2) (one : B.k = 1)
    (zero : D.v = 0) : False := by
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp B.two
  obtain ⟨m,r,a,b,hx,hy,an,_,form,same⟩ := B.nine_shape M pair one hi hj ne
  let P := (B.input M).map curveRed
  let x := curveRed (B.point hi 0)
  let y := curveRed (B.point hj 0)
  have diff : x ≠ y := by
    unfold x y
    rw [A.origin,A.origin]
    exact fun e => ne (A.inj hi hj ((algebraMap F K).injective e))
  have dp : P.natDegree = 3 := by unfold P; rw [B.input_degree,pair,one]
  have cn : curveRed (B.mu M) ≠ 0 := by
    rw [Ne,curveRed_zero,HigherCluster.mu,curveInt_val,norm_inv,B.unit_input M zero,inv_one]
    exact lt_irrefl _
  have dv : (A.V.map curveRed).natDegree < 14 := by
    have le := (B.w_degree A.rep).1
    rw [pair,one] at le; omega
  obtain ⟨l,li,lj⟩ := nine_linear diff dv (B.zero_row A zero hi) (B.zero_row A zero hj)
  obtain ⟨lb,ub⟩ := B.zero_degrees A zero
  obtain ⟨Q,d,qn,le,rep,val⟩ := B.normalize_derivative (B.zero_rep A zero) (by omega) ub
  obtain ⟨dn,w,ew,di⟩ := B.nine_contact A zero le val hi li
  obtain ⟨_,w',ew',dj⟩ := B.nine_contact A zero le val hj lj
  rw [←same,show w' = w from curveIn_inj (ew'.trans ew.symm)] at dj
  have deg : (Q.map curveRed).natDegree ≤ 8 := by
    have count := B.budget rep
    rw [pair] at count
    have der := natDegree_derivative_le (h-1)
    rw [←C_1 (R := ℚ),natDegree_sub_C,C_1] at der
    have := D.hi
    have := D.dh
    omega
  have nz := pow_ne_zero 7 dn
  exact nine_translate dp (by rw [natDegree_C_mul nz]; exact deg)
    (mul_ne_zero (C_ne_zero.mpr nz) qn) dn hx hy diff form an cn di dj

end
end A066023.Parametric
