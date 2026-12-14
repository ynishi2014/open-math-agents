import A066023OutputObservation
import A066023OutputOrders
import A066023OutputWeightProduct
import A066023OutputFactors

/-! Equality in the weight bound for three marks with a high mark. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P : Bi} {S : Finset ℕ} {a : ℕ → ℕ} {i j q k : ℕ}

theorem Jet.remove_linear (h : Jet ((X - C (sPoly i))*P) i k) : Jet P i (k-1) := by
  intro j
  have hj := h (j+1)
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right, coeff_X_mul,
    show k-(j+1) = k-1-j by omega] at hj
  exact hj

theorem Jet.remove_other (hi : i < 7) (hj : j < 7) (hne : j ≠ i)
    (h : Jet ((X - C (sPoly i))*P) j k) : Jet P j k := by
  have hz : cappedOrder (X - C (sPoly i)) j k = 0 := by
    by_contra! he
    have hh := (jet_one _ _).mp ((jet_capped _ _ _).mono (Nat.pos_of_ne_zero he))
    rw [eval_sub, eval_X, eval_C, ← reduceF_zero, map_sub, sub_eq_zero] at hh
    exact distinct_marks hj hi hne hh
  simpa [hz] using h.cancel

def dropAt (a : ℕ → ℕ) (i j : ℕ) : ℕ := if j = i then a i - 1 else a j

theorem sum_dropAt (hi : i ∈ S) (ha : 0 < a i) :
    ∑ j ∈ S, a j = (∑ j ∈ S, dropAt a i j) + 1 := by
  rw [← sum_erase_add _ _ hi, ← sum_erase_add S (dropAt a i) hi]
  have he : ∑ j ∈ S.erase i, dropAt a i j = ∑ j ∈ S.erase i, a j :=
    sum_congr rfl fun _ hj => if_neg (mem_erase.mp hj).1
  rw [he,dropAt,if_pos rfl]
  omega

theorem Jets.remove_linear (hs : S ⊆ range 7) (hi : i ∈ S)
    (h : Jets ((X - C (sPoly i))*P) S a) : Jets P S (dropAt a i) := by
  intro j hj
  unfold dropAt
  split_ifs with he
  · subst j; exact (h i hi).remove_linear
  · exact (h j hj).remove_other (mem_range.mp (hs hi)) (mem_range.mp (hs hj)) he

theorem Jets.low_divisor (hs : S ⊆ range 7) (hc : S.card = 3) (hh : ∃ i ∈ S, 4 ≤ i)
    (hq : q = ∑ j ∈ S, a j) (hp : 0 < q) (hj : Jets P S a)
    (hw : WeightLE P (2*q)) (hn : ¬ C (sPoly 7) ∣ P) :
    ∃ i ∈ S, i ≤ 3 ∧ 0 < a i ∧ X - C (sPoly i) ∣ P := by
  have hl := hj.equality_low hs hn hq hw
  have hbig : ∃ i ∈ S, q < 3*a i := by
    by_contra! h
    obtain ⟨j,hj,hj'⟩ := hh
    have ht := sum_lt_sum h ⟨j,hj,by rw [hl j hj hj',mul_zero]; exact hp⟩
    rw [← Finset.mul_sum, ← hq, sum_const, hc, smul_eq_mul] at ht
    exact lt_irrefl _ ht
  obtain ⟨i,hi,ha⟩ := hbig
  have hi' : i ≤ 3 := le_of_not_gt fun e => by have := hl i hi e; omega
  refine ⟨i,hi,hi',by omega,dvd_iff_isRoot.mpr ?_⟩
  change P.eval (sPoly i) = 0
  by_contra he
  have hd := hj i hi 0
  rw [taylor_coeff_zero, Nat.sub_zero] at hd
  have hu := (natDegree_le_of_dvd hd he).trans (hw.eval_mark hi')
  rw [natDegree_pow,F_degree] at hu
  omega


theorem Jets.equality (hs : S ⊆ range 7) (hc : S.card = 3) (hh : ∃ i ∈ S, 4 ≤ i)
    (hq : q = ∑ j ∈ S, a j) (hp : P ≠ 0) (hj : Jets P S a)
    (hw : WeightLE P (2*q)) :
    ∃ k ≤ q, ∃ U : Bi, ∃ z : ℤ, LowProduct k U ∧ P = U * C (C z) := by
  induction q using Nat.strong_induction_on generalizing a P with
  | h q ih =>
    by_cases hz : q = 0
    · rw [hz] at hw ⊢
      exact ⟨0,le_rfl,1,(P.coeff 0).coeff 0,LowProduct.one,by rw [one_mul]; exact wt_zero_form hw⟩
    by_cases hd : C (sPoly 7) ∣ P
    · obtain ⟨Q,rfl⟩ := hd
      have hn : Q ≠ 0 := fun e => hp (by rw [e,mul_zero])
      have hv := (hw.removeF hn).2
      have ha := Jets.forces_positive hs hc hn hj (hw.mono (by omega))
      have he := sum_drop_eq ha
      obtain ⟨k,hk,U,z,hu,hu'⟩ := ih _ (by omega : (∑ j ∈ S, dropOne a j) < q)
        rfl hn hj.removeF (hv.mono (by omega))
      refine ⟨k+1,by omega,_,z,hu.cyclo,?_⟩
      rw [hu']
      ring
    obtain ⟨i,hi,hi',ha,Q,rfl⟩ := Jets.low_divisor hs hc hh hq (by omega) hj hw hd
    have hn : Q ≠ 0 := fun e => hp (by rw [e,mul_zero])
    have he := sum_dropAt hi ha
    have hb := hw.bound
    rw [wt_mul (X_sub_C_ne_zero _) hn] at hb
    have hl := (weight_wt (X - C (sPoly i))).output
    rw [natDegree_X_sub_C] at hl
    obtain ⟨k,hk,U,z,hu,hu'⟩ := ih _ (by omega : (∑ j ∈ S, dropAt a i j) < q)
      rfl hn (hj.remove_linear hs hi) ((weight_wt Q).mono (by omega))
    refine ⟨k+1,by omega,_,z,hu.linear hi',?_⟩
    rw [hu']
    ring

end A066023.OutputDegree

