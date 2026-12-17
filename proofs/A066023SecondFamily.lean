import Mathlib

/-! A standalone version of A066023FifthFamily with just the elementary
identities from CandidateImage. It requires no local imports or tables. -/

namespace A066023.SecondFamily
open Finset

def mark (n i : ℕ) : ℤ := ∑ j ∈ range i, (-(n:ℤ))^j

theorem mark_mul (n i : ℕ) :
    ((n : ℤ) + 1) * mark n i = 1 - (-(n : ℤ)) ^ i := by
  induction i with
  | zero => simp [mark]
  | succ i ih =>
    rw [show mark n (i+1) = mark n i + (-(n : ℤ)) ^ i from sum_range_succ _ i,
      mul_add, ih, pow_succ]
    ring

theorem mark_seven (n : ℕ) :
    ((n : ℤ) + 1) * mark n 7 = (n : ℤ)^7 + 1 := by
  rw [mark_mul]
  ring

/- Expand the product at the seven marked roots. Its error has both
the geometric sum in a and the factor y+1. -/
set_option maxHeartbeats 800000 in
theorem seven_product (a y : ℤ) :
    (∑ i ∈ range 7, a^i) * (y + 1) ∣
      (∏ i ∈ range 7, (y + a^i)) - (y^7 + 1) := by
  refine ⟨y^5 + (a^5+a^3+a-1)*y^4 + (a^9+a^7+a^6-a+1)*y^3 +
    (a^12+a^10+a^8-a^7+a-1)*y^2 + (a^14-a^8+a^7-a+1)*y +
    (a^15-a^14+a^8-a^7+a-1), ?_⟩
  simp only [sum_range_succ, sum_range_zero, prod_range_succ, prod_range_zero]
  ring

def input (k : ℕ) := 64*k^4
def output (k : ℤ) :=
  let n := 64*k^4
  (n+1)*(k+8*k^3*n^3) + 32*k^4*n*(n-1)

theorem pair (k : ℤ) :
    let n := 64*k^4
    let m := output k
    (m+n^2)*(m-n^3) = (n^7+1)*((n+1)^2*k^2) := by
  dsimp [output]
  ring

theorem linear_factor (k : ℤ) : 64*k^4+1 ∣ output k+1 := by
  refine ⟨k+8*k^3*(64*k^4)^3+2048*k^8-64*k^4+1,?_⟩
  dsimp [output]
  ring

theorem fourth_lt {k : ℤ} (hk : 0 < k) : (64*k^4)^4 < output k := by
  let x := k-1
  have hx : 0 ≤ x := by omega
  rw [show k = x+1 by omega, ← sub_pos]
  dsimp [output]
  ring_nf
  positivity

theorem lt_fifth {k : ℤ} (hk : 0 < k) : output k < (64*k^4)^5 := by
  let x := k-1
  have hx : 0 ≤ x := by omega
  rw [show k = x+1 by omega, ← sub_pos]
  dsimp [output]
  ring_nf
  positivity

theorem two_labels {n : ℕ} {m : ℤ} (linear : (n:ℤ)+1 ∣ m+1)
    (both : (n:ℤ)^7+1 ∣ (m+(n:ℤ)^2)*(m-(n:ℤ)^3)) :
    (n:ℤ)^7+1 ∣ m^7+1 := by
  have small : (n:ℤ)^7+1 ∣ ∏ i ∈ ({2,3} : Finset ℕ), (m+(-(n:ℤ))^i) := by
    simpa [sub_eq_add_neg, show (-(n:ℤ))^3 = -(n:ℤ)^3 by ring] using both
  have all := small.trans (prod_dvd_prod_of_subset _ (range 7) _ (by decide))
  have dif := seven_product (-(n:ℤ)) m
  change mark n 7 * (m+1) ∣ _ at dif
  have d : (n:ℤ)^7+1 ∣ mark n 7 * (m+1) := by
    rw [← mark_seven, mul_comm ((n:ℤ)+1)]
    exact mul_dvd_mul_left _ linear
  exact (dvd_sub_right all).mp (d.trans dif)

theorem divides (k : ℕ) : (input k:ℤ)^7+1 ∣ output k ^ 7 + 1 := by
  have n : (input k:ℤ) = 64*(k:ℤ)^4 := by simp [input]
  apply two_labels
  · rw [n]
    exact linear_factor _
  rw [n]
  exact ⟨_,pair (k:ℤ)⟩

theorem family {k : ℕ} (hk : 0 < k) :
    let n := input k
    let m := (output k).toNat
    2 ≤ n ∧ n^4 < m ∧ m < n^5 ∧ n^7+1 ∣ m^7+1 := by
  have big : 2 ≤ input k := by
    have : 1 ≤ k^4 := Nat.one_le_pow 4 k hk
    unfold input
    omega
  have h : (0:ℤ) < k := by exact_mod_cast hk
  have cast : (input k:ℤ) = 64*(k:ℤ)^4 := by simp [input]
  have low := fourth_lt h
  have high := lt_fifth h
  rw [← cast] at low high
  have pos := le_trans (by positivity : (0:ℤ) ≤ (input k:ℤ)^4) low.le
  have he := Int.toNat_of_nonneg pos
  refine ⟨big,?_,?_,?_⟩
  · exact_mod_cast (show (input k:ℤ)^4 < ((output k).toNat:ℤ) by rwa [he])
  · exact_mod_cast (show ((output k).toNat:ℤ) < (input k:ℤ)^5 by rwa [he])
  · exact_mod_cast (show (input k:ℤ)^7+1 ∣ ((output k).toNat:ℤ)^7+1 by
      rw [he]; exact divides _)

theorem increasing : StrictMono input := by
  intro a b lt
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide)) (by decide)

def twoBelowFifth (n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ a b : ℕ, n < a ∧ a < b ∧ b < n^5 ∧ n^7+1 ∣ a^7+1 ∧ n^7+1 ∣ b^7+1

theorem two_solutions {k : ℕ} (hk : 0 < k) : twoBelowFifth (input k) := by
  obtain ⟨big,lo,hi,dv⟩ := family hk
  let n := input k
  have hn : 1 < n := big
  refine ⟨big,n^3,(output k).toNat,?_,?_,hi,?_,dv⟩
  · simpa using pow_lt_pow_right₀ hn (show 1 < (3:ℕ) by decide)
  · exact (pow_lt_pow_right₀ hn (show 3 < (4:ℕ) by decide)).trans lo
  · refine ⟨n^7*(n^7-1)+1, ?_⟩
    have one : 1 ≤ n^7 := one_le_pow₀ hn.le
    zify [one]
    ring

theorem infinitely_many : {n | twoBelowFifth n}.Infinite := by
  have inj : Function.Injective (fun k : ℕ => input (k+1)) := by
    intro i j e
    exact Nat.add_right_cancel (increasing.injective e)
  apply (Set.infinite_range_of_injective inj).mono
  rintro n ⟨k,rfl⟩
  exact two_solutions (Nat.succ_pos k)

example : input 1 = 64 ∧ output 1 = 136443969 := by decide
example : input 2 = 1024 ∧ twoBelowFifth 1024 := ⟨by decide, two_solutions (k := 2) (by decide)⟩
example : input 0 = 0 ∧ output 0 = 0 ∧ ¬ twoBelowFifth 0 := by simp [input,output,twoBelowFifth]

end A066023.SecondFamily

