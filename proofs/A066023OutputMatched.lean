import A066023OutputCycloPower

/-! From independent equations matching the two top layers to the
residual family. Only the values of the multipliers at y are needed. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {n d b w H B : ℕ} {t c : ℤ} {P Q : Bi} {S : Finset ℕ}

def Matched (n : ℕ) (t : ℤ) (P Q : Bi) (w b B : ℕ) : Prop :=
  ∃ a₀ a₁ : ℝ, let y := (t:ℝ) * (n:ℝ)⁻¹ ^ 2
    layer Q (6*b+2) y 0 = layer P w y 0 * a₀ ∧
    layer Q (6*b+2) y 1 = layer P w y 1 * a₀ + layer P w y 0 * a₁ ∧
    (mass Q:ℝ) + 2 * (((P.natDegree:ℝ)+1) * height P) * (|a₀|+|a₁|) ≤ B

theorem Matched.bounds (hc : Candidate n t) (hw : WeightLE P w) (hv : value P n t = 0)
    (hq : WeightLE Q (6*b+2)) (he : value Q n t = mark n 7 ^ b * c)
    (h : Matched n t P Q w b B) : height Q ≤ B ∧ c.natAbs ≤ 2^b * B := by
  obtain ⟨a₀,a₁,h₀,h₁,hm⟩ := h
  constructor
  · apply (height_le_mass Q).trans
    have hle : (mass Q:ℝ) ≤ B := (le_add_of_nonneg_right (by positivity)).trans hm
    exact_mod_cast hle
  have hle := (quotient_bound hc hw hv hq he (a₀ := a₀) (a₁ := a₁) ⟨h₀,h₁⟩).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact_mod_cast hle

def matchedBudget (d H : ℕ) := (2*d)^(4000*d) * H^6

theorem residual_constants (hd : 0 < d) (H : ℕ) :
    matchedBudget d H + 2^(2*d) * matchedBudget d H * 7^(2*d)
      ≤ (2*d)^(4096*d) * H^6 := by
  have hp : 14 ≤ (2*d)^4 := (by decide : 14 ≤ 2^4).trans (Nat.pow_le_pow_left (by omega) _)
  have hle : matchedBudget d H ≤ 14^(2*d) * matchedBudget d H :=
    Nat.le_mul_of_pos_left _ (by positivity)
  rw [mul_right_comm,← mul_pow]
  calc
    _ ≤ 2 * (14^(2*d) * matchedBudget d H) := by rw [two_mul (14^(2*d) * matchedBudget d H)]; exact Nat.add_le_add_right hle _
    _ ≤ (2*d) * (((2*d)^4)^(2*d) * matchedBudget d H) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _))
    _ = (2*d)^(1+(4*(2*d)+4000*d)) * H^6 := by
      rw [matchedBudget,← pow_mul,pow_add,pow_add,pow_one]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

def MatchedFamily (S : Finset ℕ) (n : ℕ) (t : ℤ) (P : Bi) : Prop :=
  let d := P.natDegree
  ∃ (w : ℕ) (V : Fin (2*d+4) → Bi), WeightLE P w ∧ LinearIndependent ℤ V ∧
    ∀ i, V i ∈ conditions S ^ (2*d) ∧ WeightLE (V i) (6*(2*d)+2) ∧
      (V i).natDegree ≤ 3*(2*d) ∧ Matched n t P (V i) w (2*d) (matchedBudget d (height P))

theorem MatchedFamily.residual (hc : Candidate n t) (hd : 0 < P.natDegree)
    (hv : value P n t = 0) (hs : mark n 7 ∣ ∏ i ∈ S, (t - mark n i))
    (h : MatchedFamily S n t P) :
    ResidualFamily S n t (2*P.natDegree) ((2*P.natDegree)^(4096*P.natDegree) * height P^6) := by
  obtain ⟨w,V,hw,hi,hV⟩ := h
  choose c he hm hz using fun i => subtract_multiple hs (hV i).1
  refine ⟨V,C (sPoly 7)^(2*P.natDegree),c,hi,?_⟩
  intro i
  obtain ⟨_,hq,hq',ha⟩ := hV i
  obtain ⟨hh,hc'⟩ := ha.bounds hc hw hv hq (he i)
  refine ⟨by rw [zsmul_eq_mul]; exact hm i, by rw [zsmul_eq_mul]; exact hz i,
    hq.sub (cyclo_power_weight _ _),cyclo_sub_degree hq' _ _,?_⟩
  exact (cyclo_sub_height ..).trans ((Nat.add_le_add hh (Nat.mul_le_mul_right _ hc')).trans
    (residual_constants hd _))


def BuildMatched (n : ℕ) (t : ℤ) : Prop :=
  ∀ P : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree → height P < n →
    value P n t = 0 → ∀ S : Finset ℕ, S ⊆ range 7 → S.card = 3 →
      MatchedFamily S n t P

theorem BuildMatched.residual (hc : Candidate n t) (h : BuildMatched n t) : BuildResidual n t := by
  intro P hp hd hh hv
  obtain ⟨S,hs,hs',hi,he⟩ := hc.high
  exact ⟨S,hs,hs',hi,(h P hp hd hh hv S hs hs').residual hc hd hv he⟩

theorem first_inequality_of_matched {G : Bi} (hc : Candidate n t)
    (h : BuildMatched n t) (hg : G ≠ 0) (hd : 0 < G.natDegree)
    (hv : value G n t = 0) :
    Real.logb 2 n ≤ 2^17 * (G.natDegree : ℝ)^2 * Real.logb 2 (2*G.natDegree)
      + 18*G.natDegree * Real.logb 2 (height G) :=
  first_inequality_of_residual hc (h.residual hc) hg hd hv

theorem exceptional_curve_of_matched {u : ℕ} {G : Bi} (hc : Candidate n t)
    (h : BuildMatched n t) (hg : G ≠ 0) (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : (cutoff u:ℝ) ≤ Real.logb 2 n) : value G n t ≠ 0 :=
  exceptional_curve_of_residual hc (h.residual hc) hg hd hm hn

end A066023.OutputDegree

