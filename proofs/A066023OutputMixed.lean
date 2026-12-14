import A066023OutputColumns
import A066023OutputBridge

/-! Mixed determinant elimination: no choice of a pencil member. -/

noncomputable section
open Polynomial Matrix Finset
namespace A066023.OutputDegree

theorem mixed_elimination {P : Bi} {B : Sq N} {n J : ℕ} {t : ℤ}
    (hn : 0 < n) (hN : 0 < N) (hp : ∃ j, (P.coeff j).coeff 0 ≠ 0)
    (hv : value P n t = 0) (hb : B.det ≠ 0)
    (hz : ∀ j, Annihilated n t (B.col j))
    (hc : ∀ i j l, ((B i j).coeff l).natAbs ≤ J * height P) :
    ∃ k s : ℕ, s ≤ P.natDegree ∧ k ≤ s * B.det.natTrailingDegree ∧
      n ≤ N.factorial * ((k+1)^N * (J^s * height P^N)) := by
  obtain ⟨A,s,hs,ha,h₀,h₁⟩ := initial_matrix hp N
  obtain ⟨M,hm,hk,h₂,h₃⟩ := exchange_columns A B s ha hb
  rw [h₀, add_zero] at hk
  have he : M.det.eval (n:ℤ) = 0 := by
    apply annihilated_det hN (t := t)
    intro j
    by_cases h : j ∈ s
    · obtain ⟨i,hi⟩ := h₂ _ h
      rw [hi]
      exact hz _
    · rw [h₃ _ h]
      exact (h₁ _ h).vanish hv
  let b (j : Fin N) := (if j ∈ s then J else 1) * height P
  have hw (i j : Fin N) : Window (M i j) M.det.natTrailingDegree (b j) := by
    intro l _
    change ((M.col j i).coeff l).natAbs ≤ _
    unfold b
    by_cases h : j ∈ s
    · obtain ⟨p,he'⟩ := h₂ _ h
      rw [he', if_pos h]
      exact hc _ _ _
    · rw [h₃ _ h, if_neg h, one_mul]
      exact (h₁ _ h).bound _ _
  have hprod : ∏ j, b j = J^s.card * height P^N := by
    unfold b
    rw [prod_mul_distrib, ← prod_filter, prod_const, prod_const]
    simp
  refine ⟨_,s.card,by omega,hk,?_⟩
  rw [← hprod]
  exact (root_le_low hn hm he).trans (window_det M b hw _ le_rfl)

theorem mixed_constants {N d H k s l : ℕ} (hd : 0 < d) (hh : 0 < H) (hN : N ≤ 12*d)
    (hs : s ≤ d) (hk : k ≤ s*l) (hl : l ≤ N*(14*d)) :
    N.factorial * ((k+1)^N * (((2*d)^(8192*d) * H^5)^s * H^N)) ≤ bound d H := by
  have hsize : N ≤ (2*d)^4 := by
    nlinarith [Nat.mul_le_mul_left d (Nat.one_le_pow 3 d hd)]
  have ho : k+1 ≤ (2*d)^8 := by
    have h := hk.trans (Nat.mul_le_mul hs (hl.trans (Nat.mul_le_mul_right _ hN)))
    nlinarith [Nat.one_le_pow 3 d hd, Nat.mul_le_mul_left (d^3) (Nat.one_le_pow 5 d hd)]
  have hfac := (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left hsize N)
  have hexp : 4*N + 8*N + 8192*d*s ≤ 2^17*d^2 := by
    nlinarith [Nat.mul_le_mul_left d hs]
  calc
    _ ≤ ((2*d)^4)^N * (((2*d)^8)^N * (((2*d)^(8192*d) * H^5)^s * H^N)) :=
      Nat.mul_le_mul hfac (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ho _))
    _ = (2*d)^(4*N + 8*N + 8192*d*s) * H^(5*s+N) := by
      rw [mul_pow ((2*d)^(8192*d)) (H^5), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        pow_add (2*d) _ (8192*d*s), pow_add (2*d) _ (8*N), pow_add H]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hexp)
      (Nat.pow_le_pow_right hh (by omega))

/-- Two auxiliary equations with smaller dependence on H than in BuildPair. -/
def ScaledPair (P R S : Bi) (n : ℕ) (t : ℤ) : Prop :=
  value R n t = 0 ∧ value S n t = 0 ∧ 0 < R.natDegree ∧
    R.natDegree + S.natDegree ≤ 12*P.natDegree ∧ R.resultant S ≠ 0 ∧
    WeightLE R (14*P.natDegree) ∧ WeightLE S (14*P.natDegree) ∧
    height R ≤ (2*P.natDegree)^(8192*P.natDegree) * height P^6 ∧
    height S ≤ (2*P.natDegree)^(8192*P.natDegree) * height P^6

def BuildScaledPair (n : ℕ) (t : ℤ) : Prop :=
  ∀ P : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree → height P < n →
    value P n t = 0 → ∃ R S, ScaledPair P R S n t

theorem bound_of_scaled_pair {P R S : Bi} {n : ℕ} {t : ℤ} (hn : 0 < n)
    (hp : ∃ j, (P.coeff j).coeff 0 ≠ 0) (hd : 0 < P.natDegree) (hv : value P n t = 0)
    (h : ScaledPair P R S n t) : n ≤ bound P.natDegree (height P) := by
  obtain ⟨hr,hs,hpR,hN,he,hR,hS,h₁,h₂⟩ := h
  let B := sylvester R S R.natDegree S.natDegree
  let J := (2*P.natDegree)^(8192*P.natDegree) * height P^5
  have hz (j) : Annihilated n t (B.col j) := by
    rcases sylvester_columns R S j with h | h
    · exact h.vanish hr
    · exact h.vanish hs
  have hc (i j l) : ((B i j).coeff l).natAbs ≤ J * height P := by
    unfold J
    rw [mul_assoc, ← pow_succ]
    rcases sylvester_columns R S j with h | h
    · exact (h.bound i l).trans h₁
    · exact (h.bound i l).trans h₂
  obtain ⟨k,s,hs',hk,hb⟩ := mixed_elimination (B := B) hn (by omega) hp hv he hz hc
  have hg : P ≠ 0 := by intro h; simp [h] at hd
  exact hb.trans (mixed_constants hd (height_pos hg) hN hs' hk
    (resultant_order_bound hR hS _ _))

theorem BuildScaledPair.estimate {n : ℕ} {t : ℤ} (h : BuildScaledPair n t)
    (hn : 0 < n) : Estimate n t := by
  apply estimate_from_normalized hn
  intro P hp hd hh hv
  obtain ⟨R,S,hpair⟩ := h P hp hd hh hv
  exact bound_of_scaled_pair hn hp hd hv hpair

theorem first_inequality_of_scaled_pair {G : Bi} {n : ℕ} {t : ℤ} (hc : Candidate n t)
    (h : BuildScaledPair n t) (hg : G ≠ 0) (hd : 0 < G.natDegree)
    (hv : value G n t = 0) :
    Real.logb 2 n ≤ 2^17 * (G.natDegree : ℝ)^2 * Real.logb 2 (2*G.natDegree)
      + 18*G.natDegree * Real.logb 2 (height G) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) hc.1
  exact (bound_iff_log hn hd (height_pos hg)).mp (h.estimate hn G hg hd hv)

theorem exceptional_curve_of_scaled_pair {n u : ℕ} {t : ℤ} {G : Bi} (hc : Candidate n t)
    (ha : BuildScaledPair n t) (hg : G ≠ 0) (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : (cutoff u:ℝ) ≤ Real.logb 2 n) : value G n t ≠ 0 := by
  have hp : 0 < n := lt_of_lt_of_le (by decide) hc.1
  apply nonzero_of_estimate (ha.estimate hp) hg hd.output ((height_le_mass G).trans hm)
  rw [← Nat.cast_le (α := ℝ), ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (by positivity)]
  push_cast
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end A066023.OutputDegree
