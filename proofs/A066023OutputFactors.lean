import A066023OutputLayers
import A066023OutputMarks

/-! Height of the quotient by a product of F and low linear factors.
These are the only factors needed in the two-layer argument. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

def sizeAt (P : Bi) (i j : ℕ) : ℕ := ((P.coeff j).coeff i).natAbs

def Scaled (P : Bi) (B : ℕ) : Prop := ∀ i j, sizeAt P i j ≤ B * 16^(i+j)

def Earlier (P : Bi) (i j B : ℕ) : Prop :=
  ∀ a b, a+b < i+j → sizeAt P a b ≤ 2*B * 16^(a+b)

theorem Earlier.shift {P : Bi} {i j B a b : ℕ} (h : Earlier P i j B)
    (hs : a+b < i+j) : 8 * sizeAt P a b ≤ B * 16^(i+j) := by
  calc
    _ ≤ 8 * (2*B * 16^(a+b)) := Nat.mul_le_mul_left _ (h _ _ hs)
    _ = B * 16^(a+b+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)

theorem Earlier.input {P : Bi} {i j B : ℕ} (h : Earlier P i j B) (k : ℕ) :
    8 * sizeAt (C ((-X)^(k+1)) * P) i j ≤ B * 16^(i+j) := by
  unfold sizeAt
  rw [coeff_C_mul]
  rcases Nat.even_or_odd (k+1) with he | ho
  · rw [he.neg_pow, coeff_X_pow_mul']
    split_ifs
    · exact h.shift (a := i-(k+1)) (b := j) (by omega)
    · simp
  · rw [ho.neg_pow, neg_mul, coeff_neg, Int.natAbs_neg, coeff_X_pow_mul']
    split_ifs
    · exact h.shift (a := i-(k+1)) (b := j) (by omega)
    · simp

theorem Earlier.output {P : Bi} {i j B : ℕ} (h : Earlier P i j B) :
    8 * sizeAt (X * P) i j ≤ B * 16^(i+j) := by
  cases j with
  | zero => simp [sizeAt]
  | succ j =>
    unfold sizeAt
    rw [coeff_X_mul]
    exact h.shift (a := i) (b := j) (by omega)

theorem sizeAt_add (P Q : Bi) (i j : ℕ) :
    sizeAt (P+Q) i j ≤ sizeAt P i j + sizeAt Q i j := by
  simp only [sizeAt, coeff_add]
  exact Int.natAbs_add_le _ _

theorem sizeAt_sub (P Q : Bi) (i j : ℕ) :
    sizeAt (P-Q) i j ≤ sizeAt P i j + sizeAt Q i j := by
  simp only [sizeAt, coeff_sub]
  exact Int.natAbs_sub_le _ _

theorem Earlier.tail {P : Bi} {i j B : ℕ} (h : Earlier P i j B) (k : ℕ) :
    8 * sizeAt ((C (sPoly (k+1)) - 1) * P) i j ≤ k * (B * 16^(i+j)) := by
  induction k with
  | zero => simp [sPoly, sizeAt]
  | succ k ih =>
    rw [show sPoly (k+1+1) = sPoly (k+1) + (-X)^(k+1) by rw [sPoly, sum_range_succ]; rfl,
      map_add, add_sub_right_comm, add_mul, Nat.succ_mul k]
    apply (Nat.mul_le_mul_left _ (sizeAt_add _ _ i j)).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add ih (h.input k)

theorem scaled_of_earlier {P : Bi} {B : ℕ}
    (h : ∀ i j, Earlier P i j B → sizeAt P i j ≤ 2*B * 16^(i+j)) : Scaled P (2*B) := by
  intro i j
  generalize he : i+j = m
  induction m using Nat.strong_induction_on generalizing i j with
  | h m ih =>
    rw [← he]
    exact h i j fun a b hab => ih (a+b) (by omega) a b rfl

theorem scaled_div_F {P : Bi} {B : ℕ} (h : Scaled (C (sPoly 7) * P) B) :
    Scaled P (2*B) := by
  apply scaled_of_earlier
  intro i j he
  have ht := he.tail 6
  norm_num only [Nat.reduceAdd] at ht
  have ha := sizeAt_sub (C (sPoly 7) * P) ((C (sPoly 7)-1) * P) i j
  rw [show C (sPoly 7) * P - (C (sPoly 7)-1) * P = P by ring] at ha
  have hb := h i j
  rw [Nat.mul_assoc]
  omega

theorem scaled_div_linear {P : Bi} {B k : ℕ} (hk : k ≤ 2)
    (h : Scaled ((X - C (sPoly (k+1))) * P) B) : Scaled P (2*B) := by
  apply scaled_of_earlier
  intro i j he
  have ht := (he.tail k).trans (Nat.mul_le_mul_right _ hk)
  have ho := he.output
  have ha := sizeAt_sub (X * P - (C (sPoly (k+1))-1) * P) ((X-C (sPoly (k+1))) * P) i j
  rw [show X * P - (C (sPoly (k+1))-1) * P - (X-C (sPoly (k+1))) * P = P by ring] at ha
  have hs := sizeAt_sub (X * P) ((C (sPoly (k+1))-1) * P) i j
  have hb := h i j
  rw [Nat.mul_assoc]
  omega

theorem scaled_div_T {P : Bi} {B : ℕ} (h : Scaled (X * P) B) : Scaled P (16*B) := by
  intro i j
  have he := h i (j+1)
  rw [sizeAt, coeff_X_mul, ← Nat.add_assoc, pow_succ] at he
  unfold sizeAt
  convert he using 1
  ring

/-- k counts factors with repetition. The overall sign can be chosen freely
when normalizing a primitive common divisor. -/
inductive LowProduct : ℕ → Bi → Prop
  | one : LowProduct 0 1
  | cyclo {k U} : LowProduct k U → LowProduct (k+1) (U * C (sPoly 7))
  | linear {k U i} : i ≤ 3 → LowProduct k U → LowProduct (k+1) (U * (X - C (sPoly i)))

theorem Scaled.mono {P : Bi} {B D : ℕ} (h : Scaled P B) (hb : B ≤ D) : Scaled P D :=
  fun i j => (h i j).trans (Nat.mul_le_mul_right _ hb)

theorem LowProduct.divide {U : Bi} {k B : ℕ} (hu : LowProduct k U) (P : Bi)
    (h : Scaled (U * P) B) : Scaled P (16^k * B) := by
  induction hu generalizing P with
  | one => simpa using h
  | @cyclo k U _ ih =>
    rw [mul_assoc] at h
    apply (scaled_div_F (ih _ h)).mono
    rw [pow_succ', mul_assoc]
    omega
  | @linear k U i hi _ ih =>
    rw [mul_assoc] at h
    rw [pow_succ', mul_assoc]
    cases i with
    | zero =>
      have he := ih _ h
      simp only [sPoly, range_zero, sum_empty, map_zero, sub_zero] at he
      exact scaled_div_T he
    | succ i =>
      apply (scaled_div_linear (by omega : i ≤ 2) (ih _ h)).mono
      omega

theorem LowProduct.quotient_height {P U : Bi} {k w W : ℕ}
    (hu : LowProduct k U) (hw : WeightLE P w) (hs : k+w ≤ W) :
    height P ≤ 2^(4*W) * height (U*P) := by
  have h : Scaled (U*P) (height (U*P)) := fun i j =>
    (coeff_le_height _ _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  apply Finset.sup_le
  intro j hj
  apply Finset.sup_le
  intro i hi
  have hd := hw _ hj _ hi
  apply (hu.divide P h i j).trans
  rw [mul_right_comm, ← pow_add, pow_mul 2 4]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 16) (by omega))

theorem LowProduct.nonzero {U : Bi} {k n : ℕ} {t : ℤ}
    (hu : LowProduct k U) (hc : Candidate n t) : specialize n t U ≠ 0 := by
  induction hu with
  | one => simp
  | cyclo _ ih =>
    rw [map_mul, specialize_mark]
    have hn : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by have := hc.1; omega)
    have h := mark_lower hc.1
    have : 0 < (n:ℤ)^6 := by positivity
    exact mul_ne_zero ih (by omega)
  | @linear _ _ i hi _ ih =>
    rw [map_mul, map_sub, specialize_mark]
    apply mul_ne_zero ih
    have ht : specialize n t X = t := by simp [specialize]
    rw [ht]
    exact (low_mark hc.1 hc.2.1 hc.2.2.1 hi).1

theorem LowProduct.cancel {P U : Bi} {k n : ℕ} {t : ℤ}
    (hu : LowProduct k U) (hc : Candidate n t) (hv : value (U * P) n t = 0) :
    value P n t = 0 := by
  change specialize n t (U * P) = 0 at hv
  rw [map_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (hu.nonzero hc)

end A066023.OutputDegree
