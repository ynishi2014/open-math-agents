import A066023OutputCycles

/-! The two top layers as integer polynomials in Y. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P Q : Bi} {w l j : ℕ}

def sample (P : Bi) (w l j : ℕ) : ℤ :=
  if 2*j+l ≤ w then (P.coeff j).coeff (w-(2*j+l)) else 0

def slice (P : Bi) (w l : ℕ) : ℤ[X] := ∑ j ∈ P.support, monomial j (sample P w l j)

theorem slice_coeff (P : Bi) (w l j : ℕ) : (slice P w l).coeff j = sample P w l j := by
  rw [slice,finsetSum_coeff,sum_eq_single j]
  · simp
  · intro i _ he
    rw [coeff_monomial,if_neg he]
  · intro h
    simp [sample,notMem_support_iff.mp h]

theorem slice_add (P Q : Bi) (w l : ℕ) : slice (P+Q) w l = slice P w l + slice Q w l := by
  ext j
  rw [coeff_add,slice_coeff,slice_coeff,slice_coeff]
  unfold sample
  split <;> simp

theorem slice_zero (w l : ℕ) : slice 0 w l = 0 := by simp [slice]

theorem slice_height (P : Bi) (w l j : ℕ) : ((slice P w l).coeff j).natAbs ≤ height P := by
  rw [slice_coeff,sample]
  split
  · exact coeff_le_height ..
  · simp

theorem slice_degree (P : Bi) (w l : ℕ) : (slice P w l).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [slice_coeff,sample,coeff_eq_zero_of_natDegree_lt hj]

theorem slice_top (hp : P ≠ 0) : slice P (wt P) 0 ≠ 0 := by
  obtain ⟨j,hj,he,_⟩ := wt_max hp
  intro h
  have hh := congrArg (fun Q : ℤ[X] => Q.coeff j) h
  rw [slice_coeff,sample,if_pos (by omega),show wt P-(2*j+0) = (P.coeff j).natDegree by omega,
    coeff_natDegree,coeff_zero] at hh
  exact (leadingCoeff_ne_zero.mpr hj) hh

theorem slice_eval (P : Bi) (w l : ℕ) (y : ℝ) :
    eval₂ (Int.castRingHom ℝ) y (slice P w l) = layer P w y l := by
  rw [slice,eval₂_finsetSum,layer]
  apply sum_congr rfl
  intro j _
  rw [eval₂_monomial,sum_eq_single (w-(2*j+l))]
  · rw [sample]
    split_ifs <;> first | omega | simp
  · intro i _ hi
    rw [if_neg (by omega)]
  · intro hi
    simp [notMem_support_iff.mp hi]

end A066023.OutputDegree

