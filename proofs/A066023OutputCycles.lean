import A066023OutputStraighten

/-! Four independent columns per full block, including the last group.
Auxiliary weights are all distinct, so independence is integral. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {S : Finset ℕ} {b i j w : ℕ} {P : Bi}

def rowX (b r : ℕ) := 6*(b-r/4) + if r%4 = 3 then 0 else r%4
def rowT (r : ℕ) := 3*(r/4) + if r%4 = 3 then 1 else 0

theorem index_bounds {r : ℕ} (hr : r < 4*b+4) :
    6*(b-rowT r/3) ≤ rowX b r ∧ rowX b r+2*rowT r ≤ 6*b+2 ∧
      rowX b r+6*rowT r ≤ 18*b+6 := by
  unfold rowX rowT
  split <;> omega

theorem index_strict {r s : ℕ} (hs : s < 4*b+4) (h : r < s) :
    rowX b r+6*rowT r < rowX b s+6*rowT s := by
  unfold rowX rowT
  split_ifs <;> omega

theorem columns_independent {V : Fin (4*b+4) → Bi}
    (h : ∀ r, ColumnAt S b (rowX b r.val) (rowT r.val) (V r)) : LinearIndependent ℤ V := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc r
  by_contra hr
  let B := univ.filter fun s => c s ≠ 0
  have hb : B.Nonempty := ⟨r,mem_filter.mpr ⟨mem_univ r,hr⟩⟩
  let k := B.max' hb
  have hk : c k ≠ 0 := (mem_filter.mp (B.max'_mem hb)).2
  have he := congrArg (fun Q : Bi => (Q.coeff (rowT k.val)).coeff (rowX b k.val)) hc
  rw [finsetSum_coeff,finsetSum_coeff,coeff_zero,coeff_zero,
    sum_eq_single_of_mem k (mem_univ k)] at he
  · rw [coeff_smul,coeff_smul,(h k).2.1,smul_eq_mul,mul_one] at he
    exact hk he
  intro m _ hne
  by_cases hz : c m = 0
  · simp [hz]
  have hle : m ≤ k := le_max' B m (mem_filter.mpr ⟨mem_univ m,hz⟩)
  have hl := index_strict k.isLt (show m.val < k.val from lt_of_le_of_ne hle (mt Fin.ext hne))
  have ho : ((V m).coeff (rowT k.val)).coeff (rowX b k.val) = 0 := by
    by_contra hn
    exact hl.not_ge ((h m).2.2.1 _ _ hn).1
  rw [coeff_smul,coeff_smul,ho,smul_zero]

theorem WeightLE.mass_bound (hw : WeightLE P w) : mass P ≤ (w+1)^2 * height P := by
  have hc : P.support.card ≤ w+1 := by
    rw [← card_range (w+1)]
    apply card_le_card
    intro j hj
    have := hw.coeff (mem_support_iff.mp hj)
    exact mem_range.mpr (by omega)
  unfold mass
  calc
    _ ≤ ∑ _j ∈ P.support, (w+1) * height P := by
      apply sum_le_sum
      intro j hj
      have ht : (P.coeff j).support.card ≤ w+1 := by
        rw [← card_range (w+1)]
        exact card_le_card fun i hi => mem_range.mpr (by have := hw j hj i hi; omega)
      apply (sum_le_card_nsmul _ _ _ (fun i _ => coeff_le_height P i j)).trans
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ht
    _ ≤ _ := by rw [sum_const,smul_eq_mul,sq,mul_assoc]; exact Nat.mul_le_mul_right _ hc

theorem ColumnAt.mass_bound (h : ColumnAt S b i j P) (hb : 2 ≤ b) (hi : i+6*j ≤ 18*b+6) :
    mass P ≤ (2*b)^(96*b) := by
  have hw : WeightLE P (6*b+3) := by
    intro d hd a ha
    have e := (h.2.2.1 _ _ (mem_support_iff.mp ha)).2
    unfold Allowed at e
    omega
  have he : 6*b+3+1 ≤ (2*b)^2 := by nlinarith
  calc
    _ ≤ (6*b+3+1)^2 * (2*(baseCost b)^(i+6*j)) :=
      hw.mass_bound.trans (Nat.mul_le_mul_left _ h.2.2.2)
    _ ≤ ((2*b)^2)^2 * (2*b*(baseCost b)^(i+6*j)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left he _) (Nat.mul_le_mul_right _ (by omega))
    _ = (2*b)^(2*2+(1+4*(i+6*j))) := by
      rw [baseCost,← pow_mul,← pow_mul,pow_add,pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

def CycleFamily (S : Finset ℕ) (b : ℕ) (V : Fin (4*b+4) → Bi) : Prop :=
  LinearIndependent ℤ V ∧ ∀ r, V r ∈ conditions S ^ b ∧ mass (V r) ≤ (2*b)^(96*b) ∧
    ∀ i j, ((V r).coeff j).coeff i ≠ 0 → Allowed b i j

theorem cycle_family (hb : 2 ≤ b) (hs : S ⊆ range 7) (hn : S.card = 3) :
    ∃ V, CycleFamily S b V := by
  choose V h using fun r : Fin (4*b+4) =>
    straight_column hb hs hn (index_bounds r.isLt).1 (index_bounds r.isLt).2.1
  exact ⟨V,columns_independent h,fun r =>
    ⟨(h r).1,(h r).mass_bound hb (index_bounds r.isLt).2.2,fun _ _ he => ((h r).2.2.1 _ _ he).2⟩⟩

end A066023.OutputDegree

