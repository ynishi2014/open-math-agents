import A066023OutputSeparate
import A066023OutputMixed

/-! Select two equations with nonzero resultant from the residual family.
The second one may have smaller T-degree. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {ι : Type} [Fintype ι] {R : ι → Bi} {n B d M : ℕ} {t : ℤ}

theorem combination_height (hR : ∀ i, height (R i) ≤ B)
    {c : ι → ℤ} (hc : ∀ i, (c i).natAbs ≤ M) :
    height (∑ i, c i • R i) ≤ Fintype.card ι * (M*B) := by
  apply Finset.sup_le
  intro j _
  apply Finset.sup_le
  intro k _
  rw [finsetSum_coeff,finsetSum_coeff]
  apply (Int.natAbs_sum_le _ _).trans
  rw [← card_univ,← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  rw [coeff_smul,coeff_smul,smul_eq_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul (hc i) ((coeff_le_height _ _ _).trans (hR i))

theorem combination_degree (hR : ∀ i, (R i).natDegree ≤ d) (c : ι → ℤ) :
    (∑ i, c i • R i).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_smul_le _ _).trans (hR i)

theorem combination_value (hR : ∀ i, value (R i) n t = 0) (c : ι → ℤ) :
    value (∑ i, c i • R i) n t = 0 := by
  change specialize n t (∑ i, c i • R i) = 0
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  rw [zsmul_eq_mul, map_mul,show specialize n t (R i) = 0 from hR i,mul_zero]

theorem selection_constants (hd : 0 < d) (H : ℕ) :
    (2*d+4)*((3*(2*d))^2 * (2^(4*(6*(2*d)+2)) * ((2*d)^(4096*d)*H^6))) ≤
      (2*d)^(8192*d) * H^6 := by
  have h : 2*d+4 ≤ (2*d)^3 := by nlinarith [Nat.mul_le_mul_left d (Nat.one_le_pow 2 d hd)]
  have h' : 3*(2*d) ≤ (2*d)^3 := by nlinarith [Nat.mul_le_mul_left d (Nat.one_le_pow 2 d hd)]
  calc
    _ ≤ (2*d)^3 * (((2*d)^3)^2 * ((2*d)^(4*(6*(2*d)+2)) * ((2*d)^(4096*d)*H^6))) :=
      Nat.mul_le_mul h (Nat.mul_le_mul (Nat.pow_le_pow_left h' _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
    _ = (2*d)^(3 + (3*2 + (4*(6*(2*d)+2) + 4096*d))) * H^6 := by
      rw [← pow_mul,pow_add,pow_add,pow_add]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))


theorem pair_of_residual {P : Bi} {S : Finset ℕ} (hn : Candidate n t)
    (hd : 0 < P.natDegree) (hs : S ⊆ range 7) (hc : S.card = 3)
    (hh : ∃ i ∈ S, 4 ≤ i)
    (hr : ResidualFamily S n t (2*P.natDegree)
      ((2*P.natDegree)^(4096*P.natDegree) * height P^6)) :
    ∃ U V, ScaledPair P U V n t := by
  let d := P.natDegree
  let B := 2^(4*(6*(2*d)+2)) * ((2*d)^(4096*d) * height P^6)
  obtain ⟨R,hj,hR⟩ := hr.quotient hs hc hh hn
  have hv := fun i => (hR i).1
  have hw := fun i => (hR i).2.1
  have ht := fun i => (hR i).2.2.1
  have hB : ∀ i, height (R i) ≤ B := fun i => (hR i).2.2.2
  obtain ⟨j,hp⟩ := hj.pos_degree hv
  have hz : R j ≠ 0 := fun e => by simp [e] at hp
  obtain ⟨c,he,hne⟩ := hj.resultant j hz
  have hm : ∀ i, (c i).natAbs ≤ (3*(2*d))^2 :=
    fun i => (he i).trans (Nat.pow_le_pow_left (ht j) _)
  have ha : B ≤ (2*d+4)*((3*(2*d))^2 * B) :=
    (Nat.le_mul_of_pos_left _ (by dsimp [d]; positivity : 0 < (3*(2*d))^2)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨R j,∑ i, c i • R i,hv j,combination_value hv c,hp,?_,hne,
    (hw j).mono (by omega),(WeightLE.combination hw c).mono (by omega),
    (hB j).trans (ha.trans (selection_constants hd _)),?_⟩
  · have := ht j
    have := combination_degree ht c
    omega
  have := combination_height hB hm
  rw [Fintype.card_fin] at this
  exact this.trans (selection_constants hd _)

def BuildResidual (n : ℕ) (t : ℤ) : Prop :=
  ∀ P : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree → height P < n →
    value P n t = 0 → ∃ S : Finset ℕ, S ⊆ range 7 ∧ S.card = 3 ∧ (∃ i ∈ S, 4 ≤ i) ∧
      ResidualFamily S n t (2*P.natDegree) ((2*P.natDegree)^(4096*P.natDegree) * height P^6)

theorem BuildResidual.pair (hc : Candidate n t) (h : BuildResidual n t) : BuildScaledPair n t := by
  intro P hp hd hh hv
  obtain ⟨S,hs,hs',hi,hr⟩ := h P hp hd hh hv
  exact pair_of_residual hc hd hs hs' hi hr

theorem first_inequality_of_residual {G : Bi} (hc : Candidate n t)
    (h : BuildResidual n t) (hg : G ≠ 0) (hd : 0 < G.natDegree)
    (hv : value G n t = 0) :
    Real.logb 2 n ≤ 2^17 * (G.natDegree : ℝ)^2 * Real.logb 2 (2*G.natDegree)
      + 18*G.natDegree * Real.logb 2 (height G) :=
  first_inequality_of_scaled_pair hc (h.pair hc) hg hd hv

theorem exceptional_curve_of_residual {u : ℕ} {G : Bi} (hc : Candidate n t)
    (h : BuildResidual n t) (hg : G ≠ 0) (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : (cutoff u:ℝ) ≤ Real.logb 2 n) : value G n t ≠ 0 :=
  exceptional_curve_of_scaled_pair hc (h.pair hc) hg hd hm hn

end A066023.OutputDegree

