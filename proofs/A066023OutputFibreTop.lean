import A066023OutputWeightLower

/-! The top two output coefficients on the cyclotomic fibre. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P : Bi} {S : Finset ℕ} {a : ℕ → ℕ} {j q : ℕ}

def markSum (S : Finset ℕ) (a : ℕ → ℕ) : ℤ[X] := ∑ i ∈ S, a i • sPoly i

theorem markSum_coeff (S : Finset ℕ) (a : ℕ → ℕ) (j : ℕ) :
    (markSum S a).coeff j = (∑ i ∈ S with j < i, (a i:ℤ)) * (-1)^j := by
  rw [markSum, finsetSum_coeff, sum_filter, sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [coeff_natCast_mul, nsmul_eq_mul, mark_coeff, ite_mul, mul_ite, mul_zero, zero_mul]

theorem markSum_bound {m : ℕ} (hs : ∀ i ∈ S, i ≤ m+1) :
    (markSum S a).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [markSum_coeff]
  have he : S.filter (j < ·) = ∅ := by
    ext i
    simp
    intro hi
    have := hs i hi
    omega
  rw [he, sum_empty, zero_mul]

theorem markSum_large (h : ∃ i ∈ S, j < i ∧ 0 < a i) :
    markSum S a ≠ 0 ∧ j ≤ (markSum S a).natDegree := by
  obtain ⟨i,hi,hi',ha⟩ := h
  have hs : 0 < ∑ k ∈ S with j < k, (a k:ℤ) :=
    sum_pos' (fun _ _ => by positivity) ⟨i,mem_filter.mpr ⟨hi,hi'⟩,by positivity⟩
  have he : (markSum S a).coeff j ≠ 0 := by
    rw [markSum_coeff]
    exact mul_ne_zero hs.ne' (pow_ne_zero _ (by decide))
  exact ⟨fun hz => he (by rw [hz,coeff_zero]),le_natDegree_of_ne_zero he⟩

theorem fibreProduct_next (S : Finset ℕ) (a : ℕ → ℕ) :
    (fibreProduct S a).nextCoeff = -reduceF (markSum S a) := by
  induction S using Finset.induction_on with
  | empty => simp [fibreProduct, markSum, nextCoeff]
  | @insert i S hi ih =>
    rw [show fibreProduct (insert i S) a =
      (X-C (reduceF (sPoly i)))^(a i) * fibreProduct S a by
        simp only [fibreProduct,prod_insert hi]]
    rw [((monic_X_sub_C _).pow _).nextCoeff_mul (fibreProduct_monic S a),
      (monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C, ih]
    simp [markSum, sum_insert hi, add_comm]

theorem Jets.fibre_top (hj : Jets P S a) (hs : S ⊆ range 7)
    (hn : ¬ C (sPoly 7) ∣ P) (hq : q = ∑ i ∈ S, a i) (hd : P.natDegree ≤ q) :
    (P.map reduceF).natDegree = q ∧ P.coeff q ≠ 0 ∧
      P.map reduceF = C (reduceF (P.coeff q)) * fibreProduct S a := by
  have hdeg := le_antisymm (natDegree_map_le.trans hd)
    (hq.le.trans (hj.fibre_degree hs hn))
  have hne : P.map reduceF ≠ 0 := mt (fibre_zero P).mp hn
  have ht : reduceF (P.coeff q) ≠ 0 := by
    rw [← coeff_map, ← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  refine ⟨hdeg,fun hz => ht (by rw [hz,_root_.map_zero]),?_⟩
  obtain ⟨Q,he⟩ := hj.product_dvd hs
  have hQ : Q ≠ 0 := fun hz => hne (by rw [he,hz,mul_zero])
  have hdQ : Q.natDegree = 0 := by
    rw [he,natDegree_mul (fibreProduct_monic _ _).ne_zero hQ, fibreProduct_degree] at hdeg
    omega
  have hmul : P.map reduceF = C (Q.coeff 0) * fibreProduct S a := by
    rw [he, mul_comm, ← eq_C_of_natDegree_eq_zero hdQ]
  have hcoeff : reduceF (P.coeff q) = Q.coeff 0 := by
    rw [← coeff_map, hmul, coeff_C_mul, ← show (fibreProduct S a).natDegree = q from
      (fibreProduct_degree S a).trans hq.symm, (fibreProduct_monic S a).coeff_natDegree, mul_one]
  rw [hcoeff, hmul]

theorem Jets.top_relation (hj : Jets P S a) (hs : S ⊆ range 7)
    (hn : ¬ C (sPoly 7) ∣ P) (hq : q = ∑ i ∈ S, a i) (hd : P.natDegree ≤ q) (hp : 0 < q) :
    reduceF (P.coeff q * markSum S a) = reduceF (-P.coeff (q-1)) := by
  obtain ⟨hdeg,_,he⟩ := hj.fibre_top hs hn hq hd
  have hc := congrArg nextCoeff he
  rw [nextCoeff_of_natDegree_pos (by omega), hdeg, coeff_map, nextCoeff_C_mul,
    fibreProduct_next, mul_neg] at hc
  rw [_root_.map_mul, _root_.map_neg, hc, neg_neg]

theorem Jets.top_degree (hj : Jets P S a) (hs : S ⊆ range 7)
    (hn : ¬ C (sPoly 7) ∣ P) (hq : q = ∑ i ∈ S, a i) (hd : P.natDegree ≤ q) (hp : 0 < q)
    (hm : markSum S a ≠ 0) (h1 : (P.coeff (q-1)).natDegree < 6)
    (h2 : (P.coeff q).natDegree + (markSum S a).natDegree < 6) :
    (P.coeff q).natDegree + (markSum S a).natDegree = (P.coeff (q-1)).natDegree := by
  have hne := (hj.fibre_top hs hn hq hd).2.1
  rw [← natDegree_mul hne hm, reduced_eq (by rwa [natDegree_mul hne hm])
      (by rwa [natDegree_neg]) (hj.top_relation hs hn hq hd hp), natDegree_neg]

end A066023.OutputDegree
