import A066023OutputReduction
import A066023OutputLayers

/-! A shorter route to the exceptional-curve lemma. One resultant of
the two small auxiliary polynomials suffices, without any local order estimate. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

theorem WeightLE.input {P : Bi} {w : ℕ} (hw : WeightLE P w) (j : ℕ) :
    (P.coeff j).natDegree ≤ w := by
  by_cases h : P.coeff j = 0
  · simp [h]
  have he := hw j (mem_support_iff.mpr h) _ (natDegree_mem_support_of_nonzero h)
  omega

theorem WeightLE.output {P : Bi} {w : ℕ} (hw : WeightLE P w) :
    2 * P.natDegree ≤ w := by
  by_cases h : P = 0
  · simp [h]
  have he := hw _ (natDegree_mem_support_of_nonzero h) _
    (natDegree_mem_support_of_nonzero (leadingCoeff_ne_zero.mpr h))
  omega

theorem resultant_order_bound {P Q : Bi} {w : ℕ} (hp : WeightLE P w) (hq : WeightLE Q w)
    (d r : ℕ) : (P.resultant Q d r).natTrailingDegree ≤ (d+r)*w := by
  let A := sylvester P Q d r
  have entry (i j : Fin (d+r)) : (A i j).natDegree ≤ w := by
    induction j using Fin.addCases
    · simp only [A,sylvester,Matrix.of_apply,Fin.addCases_left]
      split_ifs
      · exact hq.input _
      · simp
    · simp only [A,sylvester,Matrix.of_apply,Fin.addCases_right]
      split_ifs
      · exact hp.input _
      · simp
  apply (natTrailingDegree_le_natDegree _).trans
  change A.det.natDegree ≤ _
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simpa [smul_eq_mul] using
    sum_le_card_nsmul univ (fun i => (A (σ i) i).natDegree) w (fun i _ => entry _ _)

def pairHeight (u : ℕ) := (2*(u+1))^(8192*(u+1)) * (2^u)^10

def Pair (n : ℕ) (t : ℤ) (u : ℕ) : Prop :=
  ∃ P Q : Bi, value P n t = 0 ∧ value Q n t = 0 ∧ 0 < P.natDegree ∧
    P.resultant Q ≠ 0 ∧ WeightLE P (14*(u+1)) ∧ WeightLE Q (14*(u+1)) ∧
    height P ≤ pairHeight u ∧ height Q ≤ pairHeight u

theorem pair_constants {u d r k : ℕ} (hd : d+r ≤ 16*(u+1)) (hk : k ≤ (d+r)*(14*(u+1))) :
    (d+r).factorial * ((k+1)^(d+r) * (pairHeight u ^ d * pairHeight u ^ r)) <
      2^cutoff u := by
  let b := u+1
  let e := 1 + Nat.clog 2 b
  let x := 2^e
  have hb : 0 < b := by unfold b; omega
  have he : 0 < e := by unfold e; omega
  have hx : 2*b ≤ x := by
    unfold x e
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hm : pairHeight u ≤ x^(8202*b) := by
    calc
      _ ≤ x^(8192*b) * x^(b*10) := by
        rw [pow_mul x b 10]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold b; omega : u ≤ b)).trans
            (Nat.pow_le_pow_left (by omega : 2 ≤ x) _)) _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hs : d+r ≤ x^4 := by
    apply le_trans _ (Nat.pow_le_pow_left hx 4)
    have h := Nat.mul_le_mul_left b (Nat.one_le_pow 3 b hb)
    change d+r ≤ 16*b at hd
    nlinarith
  have ht : k+1 ≤ x^8 := by
    apply le_trans _ (Nat.pow_le_pow_left hx 8)
    have h := Nat.mul_le_mul_left (b^2) (Nat.one_le_pow 6 b hb)
    have hl : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
    change k ≤ (d+r)*(14*b) at hk
    change d+r ≤ 16*b at hd
    nlinarith [Nat.mul_le_mul_right (14*b) hd]
  rw [← pow_add (pairHeight u)]
  calc
    _ ≤ (x^4)^(d+r) * ((x^8)^(d+r) * (x^(8202*b))^(d+r)) :=
      Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hs _))
        (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) (Nat.pow_le_pow_left hm _))
    _ = 2^(e*((4+8+8202*b)*(d+r))) := by
      rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add, ← pow_mul]
      unfold x
      rw [← pow_mul, ← add_assoc 4 8 (8202*b)]
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      change _ < 2^18*b^2*e
      rw [mul_comm _ e]
      apply Nat.mul_lt_mul_of_pos_left _ he
      change d+r ≤ 16*b at hd
      nlinarith [Nat.mul_le_mul_left (4+8+8202*b) hd]

theorem lt_cutoff_of_pair {n u : ℕ} {t : ℤ} (hn : 0 < n) (h : Pair n t u) :
    n < 2^cutoff u := by
  obtain ⟨P,Q,hp,hq,hd,he,hw,hw',ha,hb⟩ := h
  have hs : P.natDegree + Q.natDegree ≤ 16*(u+1) := by
    have := hw.output
    have := hw'.output
    omega
  have hk := resultant_order_bound hw hw' P.natDegree Q.natDegree
  exact lt_of_le_of_lt ((elimination_bound hn hd hp hq he).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left ha _)))))
    (pair_constants hs hk)

/-- The only outstanding premise in this version is the first pair.
It does not require the local intersection computation or a resultant with G. -/
def PairConstruction (n : ℕ) (t : ℤ) : Prop :=
  ∀ (u : ℕ) (P : Bi), (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree →
    P.natDegree ≤ u → height P ≤ 2^u → height P < n → value P n t = 0 → Pair n t u

theorem exceptional_curve_of_pair {n u : ℕ} {t : ℤ} {G : Bi} (hc : Candidate n t)
    (ha : PairConstruction n t) (hg : G ≠ 0) (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : (cutoff u:ℝ) ≤ Real.logb 2 n) : value G n t ≠ 0 := by
  have hp : 0 < n := lt_of_lt_of_le (by decide) hc.1
  have hk : 2^cutoff u ≤ n := by
    rw [← Nat.cast_le (α := ℝ), ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
      (by positivity) (by positivity)]
    push_cast
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hh := (height_le_mass G).trans hm
  by_cases hd0 : G.natDegree = 0
  · exact zero_degree_nonzero hg hd0 hh hk
  intro hv
  obtain ⟨P, hx, he, hb, hz⟩ := strip_input hp hg hv
  have hu : 2^u < n := (Nat.pow_lt_pow_right (by decide : 1 < 2) (input_lt_cutoff u)).trans_le hk
  exact (lt_cutoff_of_pair hp (ha u P hx (by omega) (he.le.trans hd.output)
    (hb.trans hh) ((hb.trans hh).trans_lt hu) hz)).not_ge hk

end A066023.OutputDegree
