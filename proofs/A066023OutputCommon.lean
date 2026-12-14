import A066023OutputJetRank
import A066023OutputEquality

/-! A common divisor of the residual family is a product of low factors
times a nonzero integer. This step uses no classification of defect one. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {S : Finset ℕ} {b : ℕ} {U Q : Bi}

def usedOrder (U : Bi) (b i : ℕ) := cappedOrder U i b
def remainingOrder (U : Bi) (b i : ℕ) := b - usedOrder U b i

theorem order_balance (hc : S.card = 3) (U : Bi) (b : ℕ) :
    (∑ i ∈ S, usedOrder U b i) + (∑ i ∈ S, remainingOrder U b i) = 3*b := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ S, b := sum_congr rfl fun i _ =>
      Nat.add_sub_of_le (cappedOrder_le U i b)
    _ = 3*b := by rw [sum_const,hc,smul_eq_mul]

theorem remaining_jets (hm : U*Q ∈ conditions S ^ b) : Jets Q S (remainingOrder U b) :=
  fun _ hi => Jet.cancel (conditions_le_jet hi b hm)

theorem remaining_weight (hc : S.card = 3) (hu : U ≠ 0)
    (hw : WeightLE (U*Q) (6*b+2)) (ht : 2*(∑ i ∈ S, usedOrder U b i) < wt U) :
    WeightLE Q (2*(∑ i ∈ S, remainingOrder U b i)+1) := by
  by_cases h : Q = 0
  · subst Q; intro j hj; simp at hj
  have hv := hw.bound
  rw [wt_mul hu h] at hv
  have he := order_balance hc U b
  exact (weight_wt Q).mono (by omega)

theorem common_weight (hs : S ⊆ range 7) (hc : S.card = 3) (hh : ∃ i ∈ S, 4 ≤ i)
    {V : Fin (b+4) → Bi} (hv : LinearIndependent ℤ V)
    (D : Bi) (c : Fin (b+4) → ℤ) (hm : ∀ i, V i - c i • D ∈ conditions S ^ b)
    (hw : ∀ i, WeightLE (V i - c i • D) (6*b+2))
    (hu : U ≠ 0) (hd : ∀ i, U ∣ V i - c i • D) :
    wt U = 2*(∑ i ∈ S, usedOrder U b i) := by
  have hj : Jets U S (usedOrder U b) := fun i _ => jet_capped U i b
  apply le_antisymm _ (Jets.weight_lower hs hc hu hj (weight_wt U))
  by_contra! ht
  choose R hR using hd
  simp_rw [hR] at hm hw
  exact jets_rank_contradiction hs hc hh (a := remainingOrder U b)
    (fun _ _ => Nat.sub_le ..) hv U D c hR (fun i => remaining_jets (hm i))
    (fun i => remaining_weight hc hu (hw i) ht)

theorem common_low (hs : S ⊆ range 7) (hc : S.card = 3) (hh : ∃ i ∈ S, 4 ≤ i)
    {V : Fin (b+4) → Bi} (hv : LinearIndependent ℤ V)
    (D : Bi) (c : Fin (b+4) → ℤ) (hm : ∀ i, V i - c i • D ∈ conditions S ^ b)
    (hw : ∀ i, WeightLE (V i - c i • D) (6*b+2))
    (hu : U ≠ 0) (hd : ∀ i, U ∣ V i - c i • D) :
    ∃ k ≤ wt U, ∃ L : Bi, ∃ z : ℤ, LowProduct k L ∧ z ≠ 0 ∧ U = L * C (C z) := by
  have he := common_weight hs hc hh hv D c hm hw hu hd
  have hj : Jets U S (usedOrder U b) := fun i _ => jet_capped U i b
  obtain ⟨k,hk,L,z,hl,hz⟩ := Jets.equality hs hc hh rfl hu hj ((weight_wt U).mono he.le)
  exact ⟨k,by omega,L,z,hl,fun h => hu (by simp [hz,h]),hz⟩

end A066023.OutputDegree

