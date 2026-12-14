import A066023OutputDecode

/-! Reading equations from the kernel. The missing top coefficient
of the multiplier product removes degree 6d+1. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {d : ℕ} {P : Bi} {V : Fin (numQ d) → Bi} {v : Vars d} {S : Finset ℕ}

theorem decode_mem (hV : CycleFamily S (2*d) V) (v : Vars d) :
    (decode V v).1 ∈ conditions S ^ (2*d) := by
  rw [decode_eq]
  change (∑ i, readQ v i • V i) ∈ conditions S ^ (2*d)
  apply Submodule.sum_mem
  intro i _
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (hV.2 i).1

theorem decode_weight (hV : CycleFamily S (2*d) V) (hv : (layerMatrix P V).mulVec v = 0) :
    WeightLE (decode V v).1 (level d) := by
  intro j _ i hi
  by_contra! hw
  have hn := mem_support_iff.mp hi
  have ha : Allowed (2*d) i j := by
    rw [decode_eq] at hn
    change ((∑ r, readQ v r • V r).coeff j).coeff i ≠ 0 at hn
    rw [finsetSum_coeff,finsetSum_coeff] at hn
    obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero hn
    apply (hV.2 r).2.2
    exact fun e => hr (by rw [coeff_smul,coeff_smul,e,smul_zero])
  obtain ⟨he,hj,hj'⟩ := allowed_excess ha hw
  have h := decode_test hv (Fin.castAdd ((6*d+2)+(6*d+1)) ⟨j/3,hj⟩)
  simp only [rowValue,Fin.addCases_left,sample] at h
  unfold level at h
  rw [← hj',if_pos (by omega),show 6*(2*d)+2+1-(2*j+0) = i by omega] at h
  exact hn h

theorem rhs_degrees (V : Fin (numQ d) → Bi) (v : Vars d) (hd : P.natDegree = d) :
    (rhs₀ P (decode V v)).natDegree ≤ 6*d ∧ (rhs₁ P (decode V v)).natDegree ≤ 6*d := by
  have h (l) (u : Fin (numA d) → ℤ) :
      (slice P (wt P) l * auxPoly u).natDegree ≤ 6*d := by
    apply (natDegree_mul_le ..).trans
    have := slice_degree P (wt P) l
    have := auxPoly_degree u
    omega
  rw [decode_eq]
  exact ⟨h _ _, (natDegree_add_le ..).trans (max_le (h _ _) (h _ _))⟩

theorem decode_match (hd : P.natDegree = d) (hv : (layerMatrix P V).mulVec v = 0) :
    slice (decode V v).1 (level d) 0 = rhs₀ P (decode V v) ∧
    slice (decode V v).1 (level d) 1 = rhs₁ P (decode V v) := by
  have hu (l j : ℕ) (h : level d < 2*j+l) :
      (slice (decode V v).1 (level d) l).coeff j = 0 := by
    rw [slice_coeff,sample,if_neg h.not_ge]
  obtain ⟨h₀,h₁⟩ := rhs_degrees V v hd
  constructor
  · ext j
    by_cases hj : j < 6*d+2
    · have h := decode_test hv (Fin.natAdd (2*d) (Fin.castAdd (6*d+1) ⟨j,hj⟩))
      simp only [rowValue,Fin.addCases_right,Fin.addCases_left,coeff_sub] at h
      exact sub_eq_zero.mp h
    rw [hu _ _ (by unfold level; omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  · ext j
    by_cases hj : j < 6*d+1
    · have h := decode_test hv (Fin.natAdd (2*d) (Fin.natAdd (6*d+2) ⟨j,hj⟩))
      simp only [rowValue,Fin.addCases_right,coeff_sub] at h
      exact sub_eq_zero.mp h
    rw [hu _ _ (by unfold level; omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem decode_degree (hV : CycleFamily S (2*d) V) (hd : P.natDegree = d)
    (hv : (layerMatrix P V).mulVec v = 0) : (decode V v).1.natDegree ≤ 3*(2*d) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra he
  have h := (decode_weight hV hv).coeff he
  unfold level at h
  have hc : ((decode V v).1.coeff j).natDegree = 0 := by omega
  have ht := (rhs_degrees V v hd).1
  rw [← (decode_match hd hv).1] at ht
  have hz := coeff_eq_zero_of_natDegree_lt (by omega :
    (slice (decode V v).1 (level d) 0).natDegree < j)
  rw [slice_coeff,sample,if_pos (by unfold level; omega),
    show level d-(2*j+0) = ((decode V v).1.coeff j).natDegree by unfold level; omega,
    coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr he) hz

end A066023.OutputDegree

