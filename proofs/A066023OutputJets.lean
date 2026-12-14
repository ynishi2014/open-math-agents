import A066023OutputResidue

/-! Simultaneous multiplicities expressed by Taylor coefficients. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

def Jet (P : Bi) (i k : ℕ) : Prop :=
  ∀ j : ℕ, sPoly 7 ^ (k-j) ∣ (taylor (sPoly i) P).coeff j

variable {P Q : Bi} {i k l : ℕ}

theorem Jet.zero (P : Bi) (i : ℕ) : Jet P i 0 := by
  simp [Jet]

theorem Jet.mono (h : Jet P i k) (hl : l ≤ k) : Jet P i l :=
  fun j => (pow_dvd_pow _ (Nat.sub_le_sub_right hl j)).trans (h j)

theorem Jet.add (hp : Jet P i k) (hq : Jet Q i k) : Jet (P+Q) i k := by
  intro j
  rw [map_add, coeff_add]
  exact dvd_add (hp j) (hq j)

theorem Jet.sub (hp : Jet P i k) (hq : Jet Q i k) : Jet (P-Q) i k := by
  intro j
  rw [map_sub, coeff_sub]
  exact dvd_sub (hp j) (hq j)

theorem Jet.mul (hp : Jet P i k) (hq : Jet Q i l) : Jet (P*Q) i (k+l) := by
  intro j
  rw [taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (taylor (sPoly i) P).coeff a * (taylor (sPoly i) Q).coeff b)]
  apply Finset.dvd_sum
  intro m hm
  have hm' := mem_range.mp hm
  have hd := mul_dvd_mul (hp m) (hq (j-m))
  rw [← pow_add] at hd
  exact (pow_dvd_pow _ (by omega)).trans hd

theorem Jet.mul_left (hp : Jet P i k) (Q : Bi) : Jet (Q*P) i k := by
  simpa using (Jet.zero Q i).mul hp

def jetIdeal (i k : ℕ) : Ideal Bi where
  carrier := {P | Jet P i k}
  add_mem' := fun hp hq => Jet.add hp hq
  zero_mem' := by change Jet 0 i k; simp [Jet]
  smul_mem' := fun a _ hp => Jet.mul_left hp a

theorem jet_one (P : Bi) (i : ℕ) : Jet P i 1 ↔ sPoly 7 ∣ P.eval (sPoly i) := by
  constructor
  · intro h
    simpa only [Nat.sub_zero, pow_one, taylor_coeff_zero] using h 0
  · intro h j
    cases j
    · simpa only [Nat.sub_zero, pow_one, taylor_coeff_zero] using h
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      exact one_dvd _

theorem jet_cyclo (i : ℕ) : Jet (C (sPoly 7)) i 1 := by
  rw [jet_one, eval_C]

theorem jet_linear (i : ℕ) : Jet (X - C (sPoly i)) i 1 := by
  simp [jet_one]

theorem jet_block {S : Finset ℕ} (hi : i ∈ S) : Jet (block S) i 1 := by
  rw [block, ← prod_erase_mul _ _ hi]
  exact (jet_linear i).mul_left _

theorem conditions_le_jet {S : Finset ℕ} (hi : i ∈ S) (k : ℕ) :
    conditions S ^ k ≤ jetIdeal i k := by
  have h1 : conditions S ≤ jetIdeal i 1 := by
    apply Ideal.span_le.mpr
    intro P hp
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact jet_cyclo i
    · exact jet_block hi
  induction k with
  | zero => exact fun P _ => Jet.zero P i
  | succ k ih =>
    rw [pow_succ (conditions S) k]
    apply Ideal.mul_le.mpr
    exact fun _ hp _ hq => Jet.mul (ih hp) (h1 hq)

theorem Jet.remove_cyclo (h : Jet (C (sPoly 7) * P) i k) : Jet P i (k-1) := by
  intro j
  by_cases hj : k ≤ j
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  have hd := h j
  rw [taylor_mul, taylor_C, coeff_C_mul, show k-j = (k-1-j)+1 by omega, pow_succ'] at hd
  exact (mul_dvd_mul_iff_left F_prime.ne_zero).mp hd

theorem Jet.fibre_dvd (h : Jet P i k) :
    (X - C (reduceF (sPoly i)))^k ∣ P.map reduceF := by
  have hd : X^k ∣ (taylor (sPoly i) P).map reduceF := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_map, reduceF_zero]
    exact (dvd_pow_self _ (by omega : k-j ≠ 0)).trans (h j)
  rw [map_taylor] at hd
  obtain ⟨Q,hQ⟩ := hd
  have he := congrArg (taylor (-(reduceF (sPoly i)))) hQ
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X, map_neg,
    ← sub_eq_add_neg] at he
  exact ⟨_,he⟩

def Jets (P : Bi) (S : Finset ℕ) (a : ℕ → ℕ) := ∀ i ∈ S, Jet P i (a i)

def fibreProduct (S : Finset ℕ) (a : ℕ → ℕ) : Fibre[X] :=
  ∏ i ∈ S, (X - C (reduceF (sPoly i)))^(a i)

theorem fibreProduct_monic (S : Finset ℕ) (a : ℕ → ℕ) : (fibreProduct S a).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

theorem fibreProduct_degree (S : Finset ℕ) (a : ℕ → ℕ) :
    (fibreProduct S a).natDegree = ∑ i ∈ S, a i := by
  rw [fibreProduct, natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]

theorem Jets.product_dvd {S : Finset ℕ} {a : ℕ → ℕ} (h : Jets P S a) (hs : S ⊆ range 7) :
    fibreProduct S a ∣ P.map reduceF := by
  apply prod_dvd_of_coprime _ (fun i hi => (h i hi).fibre_dvd)
  intro i hi j hj hij
  apply IsCoprime.pow
  rw [(prime_X_sub_C _).irreducible.coprime_iff_not_dvd, dvd_iff_isRoot]
  simp [IsRoot, distinct_marks (mem_range.mp (hs hi)) (mem_range.mp (hs hj)) hij, sub_eq_zero]

end A066023.OutputDegree
