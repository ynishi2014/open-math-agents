import A066023OutputSupport

/-! A distinguished term of auxiliary weight i + 6j, with a bound on
the total weighted cost of all lower terms. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

def Lower (h a b : ℕ) := a+6*b < h

def Lead (c i j t : ℕ) (P : Bi) : Prop :=
  ∃ E K, P = term i j + E ∧ Expansion c (Lower (i+6*j)) E K ∧ c*K ≤ t*c^(i+6*j)

variable {P Q : Bi} {i j a b c t u : ℕ}

theorem Lead.atom (c i j : ℕ) : Lead c i j 0 (term i j) :=
  ⟨0,0,by rw [add_zero],.zero,by simp⟩

theorem Lead.one (c : ℕ) : Lead c 0 0 0 1 := by simpa [term] using Lead.atom c 0 0

theorem Lead.mul (h : Lead c i j t P) (g : Lead c a b u Q) (hc : 0 < c) (ht : t ≤ c) :
    Lead c (i+a) (j+b) (t+2*u) (P*Q) := by
  obtain ⟨E,K,he,he',hk⟩ := h
  obtain ⟨D,L,hd,hd',hl⟩ := g
  have hs : c^(i+6*j)+K ≤ 2*c^(i+6*j) := by
    have := Nat.le_of_mul_le_mul_left (hk.trans (Nat.mul_le_mul_right _ ht)) hc
    omega
  have hp : Expansion c (fun m n => m+6*n ≤ i+6*j) P (2*c^(i+6*j)) := by
    rw [he]
    exact .le (.add (.atom le_rfl) (he'.mono fun _ _ e => Nat.le_of_lt e)) hs
  refine ⟨E*term a b+P*D, K*c^(a+6*b)+2*c^(i+6*j)*L,?_,?_,?_⟩
  · rw [← term_mul,he,hd]
    ring
  · apply Expansion.add
    · apply he'.mul (Expansion.atom (p := fun m n => m+6*n ≤ a+6*b) (i := a) (j := b) le_rfl)
      unfold Lower
      intros
      omega
    · apply hp.mul hd'
      unfold Lower
      intros
      omega
  · rw [show i+a+6*(j+b) = i+6*j+(a+6*b) by omega,pow_add]
    calc
      _ = c*K*c^(a+6*b) + 2*c^(i+6*j)*(c*L) := by ring
      _ ≤ t*c^(i+6*j)*c^(a+6*b) + 2*c^(i+6*j)*(u*c^(a+6*b)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_left _ hl)
      _ = _ := by ring

theorem mark_expansion (hc : 0 < c) (hi : i ≤ 6) :
    Expansion c (Lower 6) (C (sPoly i)) (i*c^5) := by
  induction i with
  | zero => simp only [sPoly,range_zero,sum_empty,map_zero,zero_mul]; exact .zero
  | succ i ih =>
    rw [show sPoly (i+1) = sPoly i + (-X)^i by rw [sPoly,sum_range_succ]; rfl,
      map_add,Nat.succ_mul]
    apply (ih (by omega)).add
    have he : Expansion c (Lower 6) (term i 0) (c^5) :=
      (Expansion.atom (by unfold Lower; omega)).le (Nat.pow_le_pow_right hc (by omega))
    simp only [term,pow_zero,mul_one] at he
    rcases Nat.even_or_odd i with h | h
    · rwa [h.neg_pow]
    · rw [h.neg_pow,map_neg]; exact .neg he

theorem lead_cyclo (hc : 0 < c) : Lead c 6 0 6 (C (sPoly 7)) := by
  refine ⟨_,_,?_,mark_expansion hc (le_refl 6),?_⟩
  · rw [show sPoly 7 = sPoly 6 + (-X)^6 by rw [sPoly,sum_range_succ]; rfl,
      map_add,Even.neg_pow (by decide : Even 6)]
    simp [term,add_comm]
  · ring_nf
    exact le_rfl

theorem lead_linear (hc : 0 < c) (hi : i ≤ 6) : Lead c 0 1 6 (X - C (sPoly i)) := by
  refine ⟨_,_,?_,(mark_expansion hc hi).neg,?_⟩
  · simp [term,sub_eq_add_neg]
  · calc
      _ = i*c^6 := by ring
      _ ≤ 6*c^6 := Nat.mul_le_mul_right _ hi

end A066023.OutputDegree

