import A066023OutputJets
import A066023OutputPair

/-! A weight lower bound for any three multiplicities. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P Q : Bi} {S : Finset ℕ} {a : ℕ → ℕ} {w : ℕ}

def dropOne (a : ℕ → ℕ) (i : ℕ) := a i - 1

theorem WeightLE.coeff {j : ℕ} (hw : WeightLE P w) (hj : P.coeff j ≠ 0) :
    (P.coeff j).natDegree + 2*j ≤ w :=
  hw j (mem_support_iff.mpr hj) _ (natDegree_mem_support_of_nonzero hj)

theorem WeightLE.of_coeff (h : ∀ j, P.coeff j ≠ 0 → (P.coeff j).natDegree + 2*j ≤ w) :
    WeightLE P w := by
  intro j hj i hi
  exact (Nat.add_le_add_right (le_natDegree_of_mem_supp _ hi) _).trans (h _ (mem_support_iff.mp hj))

theorem WeightLE.mono (hw : WeightLE P w) {v : ℕ} (hv : w ≤ v) : WeightLE P v :=
  fun j hj i hi => (hw j hj i hi).trans hv

theorem WeightLE.sub (hp : WeightLE P w) (hq : WeightLE Q w) : WeightLE (P-Q) w := by
  intro j hj i hi
  by_contra h
  have hzero (R : Bi) (hr : WeightLE R w) : (R.coeff j).coeff i = 0 := by
    by_contra he
    have hn : R.coeff j ≠ 0 := fun e => he (by rw [e,coeff_zero])
    exact h (hr j (mem_support_iff.mpr hn) i (mem_support_iff.mpr he))
  apply mem_support_iff.mp hi
  rw [coeff_sub,coeff_sub,hzero P hp,hzero Q hq,sub_self]

theorem WeightLE.removeF (hw : WeightLE (C (sPoly 7) * P) w) (hp : P ≠ 0) :
    6 ≤ w ∧ WeightLE P (w-6) := by
  have h (j) (hj : P.coeff j ≠ 0) : 6 + (P.coeff j).natDegree + 2*j ≤ w := by
    have hs := hw.coeff (j := j) (by rw [coeff_C_mul]; exact mul_ne_zero F_prime.ne_zero hj)
    rwa [coeff_C_mul,natDegree_mul F_prime.ne_zero hj,F_degree] at hs
  constructor
  · have := h _ (leadingCoeff_ne_zero.mpr hp)
    omega
  · apply WeightLE.of_coeff
    intro j hj
    have := h _ hj
    omega

theorem Jets.removeF (hj : Jets (C (sPoly 7) * P) S a) : Jets P S (dropOne a) :=
  fun i hi => (hj i hi).remove_cyclo

theorem Jets.fibre_degree (hj : Jets P S a) (hs : S ⊆ range 7) (hn : ¬ C (sPoly 7) ∣ P) :
    (∑ i ∈ S, a i) ≤ (P.map reduceF).natDegree := by
  rw [← fibreProduct_degree]
  exact natDegree_le_of_dvd (hj.product_dvd hs) (mt (fibre_zero P).mp hn)

theorem sum_drop_le (S : Finset ℕ) (a : ℕ → ℕ) :
    ∑ i ∈ S, a i ≤ (∑ i ∈ S, dropOne a i) + S.card := by
  calc
    _ ≤ ∑ i ∈ S, (dropOne a i + 1) := sum_le_sum (by intro i _; unfold dropOne; omega)
    _ = _ := by simp [sum_add_distrib]

theorem sum_drop_eq (ha : ∀ i ∈ S, 0 < a i) :
    ∑ i ∈ S, a i = (∑ i ∈ S, dropOne a i) + S.card := by
  calc
    _ = ∑ i ∈ S, (dropOne a i + 1) := sum_congr rfl fun i hi => (Nat.sub_add_cancel (ha i hi)).symm
    _ = _ := by simp [sum_add_distrib]

theorem sum_drop_strict (hc : S.card = 3) (h : ∃ i ∈ S, a i = 0) :
    ∑ i ∈ S, a i ≤ (∑ i ∈ S, dropOne a i) + 2 := by
  obtain ⟨i,hi,hz⟩ := h
  have he := sum_drop_le (S.erase i) a
  rw [← sum_erase_add _ _ hi, ← sum_erase_add S (dropOne a) hi, hz,
    show dropOne a i = 0 by simp [dropOne,hz]]
  rw [card_erase_of_mem hi,hc] at he
  simpa using he

theorem Jets.weight_lower (hs : S ⊆ range 7) (hc : S.card = 3) (hp : P ≠ 0)
    (hj : Jets P S a) (hw : WeightLE P w) : 2 * (∑ i ∈ S, a i) ≤ w := by
  induction w using Nat.strong_induction_on generalizing P a with
  | h w ih =>
    by_cases hd : C (sPoly 7) ∣ P
    · obtain ⟨Q,rfl⟩ := hd
      have hq : Q ≠ 0 := fun h => hp (by rw [h,mul_zero])
      obtain ⟨hw',hv⟩ := hw.removeF hq
      have hu := ih _ (by omega : w-6 < w) hq hj.removeF hv
      have ht := sum_drop_le S a
      omega
    · have hl := (hj.fibre_degree hs hd).trans natDegree_map_le
      exact (Nat.mul_le_mul_left 2 hl).trans hw.output

theorem Jets.forces_positive (hs : S ⊆ range 7) (hc : S.card = 3) (hp : P ≠ 0)
    (hj : Jets (C (sPoly 7) * P) S a)
    (hw : WeightLE (C (sPoly 7) * P) (2*(∑ i ∈ S, a i)+1)) : ∀ i ∈ S, 0 < a i := by
  by_contra! hz
  obtain ⟨hm,hv⟩ := hw.removeF hp
  have hl := Jets.weight_lower hs hc hp hj.removeF hv
  have ht := sum_drop_strict hc (by simpa using hz : ∃ i ∈ S, a i = 0)
  omega

end A066023.OutputDegree
