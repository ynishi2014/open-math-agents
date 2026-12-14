import A066023OutputPair
import A066023OutputFactors

/-! Separate the common small pair from the additional choice of a pencil
member needed for the prescribed coefficient 18 in the first inequality. -/

noncomputable section
open Polynomial
namespace A066023.OutputDegree

def smallHeight (P : Bi) := (2*P.natDegree)^(8192*P.natDegree) * height P^10

def SmallPair (P R S : Bi) (n : ℕ) (t : ℤ) : Prop :=
  value R n t = 0 ∧ value S n t = 0 ∧ 0 < R.natDegree ∧
    R.natDegree = S.natDegree ∧ R.resultant S ≠ 0 ∧
    WeightLE R (14*P.natDegree) ∧ WeightLE S (14*P.natDegree) ∧
    height R ≤ smallHeight P ∧ height S ≤ smallHeight P

def BuildPair (n : ℕ) (t : ℤ) : Prop :=
  ∀ P : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree → height P < n →
    value P n t = 0 → ∃ R S, SmallPair P R S n t

/-- The order selection in (9) is a separate, currently unproved premise. -/
def SelectMember : Prop :=
  ∀ P R S : Bi, (∃ j, (P.coeff j).coeff 0 ≠ 0) → 0 < P.natDegree →
    0 < R.natDegree → R.natDegree = S.natDegree → R.resultant S ≠ 0 →
    ∃ h : ℕ, h ≤ P.natDegree + 1 ∧ P.resultant (R + h • S) ≠ 0 ∧
      (P.resultant (R + h • S)).natTrailingDegree ≤
        P.natDegree * (R.resultant S).natTrailingDegree

theorem BuildPair.toPairConstruction {n : ℕ} {t : ℤ} (h : BuildPair n t) :
    PairConstruction n t := by
  intro u P hp hd hu ha hb hv
  obtain ⟨R,S,hr,hs,hrd,_,he,hR,hS,h1,h2⟩ := h P hp hd hb hv
  have hl : smallHeight P ≤ pairHeight u := by
    unfold smallHeight pairHeight
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left ha _)
    exact (Nat.pow_le_pow_left (show 2*P.natDegree ≤ 2*(u+1) by omega) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  exact ⟨R,S,hr,hs,hrd,he,fun j hj i hi => (hR j hj i hi).trans (by omega),
    fun j hj i hi => (hS j hj i hi).trans (by omega),h1.trans hl,h2.trans hl⟩

theorem pencil_height {P R S : Bi} {h : ℕ} (hd : 0 < P.natDegree) (hh : h ≤ P.natDegree + 1)
    (hr : height R ≤ smallHeight P) (hs : height S ≤ smallHeight P) :
    height (R + h • S) ≤ (2*P.natDegree)^(2^15*P.natDegree) * height P^10 := by
  let d := P.natDegree
  have he : height (R + h • S) ≤ (h+1)*smallHeight P := by
    apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro i _
    apply (sizeAt_add _ _ i j).trans
    rw [sizeAt, sizeAt, coeff_smul, coeff_smul, nsmul_eq_mul, Int.natAbs_mul,
      Int.natAbs_natCast, Nat.succ_mul, add_comm _ (smallHeight P)]
    exact Nat.add_le_add ((coeff_le_height R i j).trans hr)
      (Nat.mul_le_mul_left _ ((coeff_le_height S i j).trans hs))
  have hh' : h+1 ≤ (2*d)^2 := by unfold d; nlinarith
  apply he.trans
  unfold smallHeight
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ hh').trans
  rw [← pow_add (2*d)]
  exact Nat.pow_le_pow_right (by unfold d; positivity) (by omega)

theorem pencil_order {d k r s l : ℕ} (hd : 0 < d) (hr : 2*r ≤ 14*d) (hs : 2*s ≤ 14*d)
    (hl : l ≤ (r+s)*(14*d)) (hk : k ≤ d*l) : k+1 ≤ (2*d)^12 := by
  have h : l ≤ (14*d)*(14*d) := hl.trans (Nat.mul_le_mul_right _ (by omega))
  have h1 : 1 ≤ d^3 := Nat.one_le_pow _ _ hd
  have h2 : (2*d)^8 ≤ (2*d)^12 := Nat.pow_le_pow_right (by positivity) (by decide)
  apply le_trans _ h2
  have h3 := Nat.mul_le_mul_left (d^3) (Nat.one_le_pow 5 d hd)
  nlinarith [Nat.mul_le_mul_left d h]

theorem BuildPair.toConstruction {n : ℕ} {t : ℤ} (h : BuildPair n t) (sel : SelectMember) :
    Construction n t := by
  intro P hp hd hb hv
  obtain ⟨R,S,hr,hs,hrd,he,hres,hR,hS,h1,h2⟩ := h P hp hd hb hv
  obtain ⟨a,ha,hn,hk⟩ := sel P R S hp hd hrd he hres
  refine ⟨R + a • S, ?_, hn, ?_, ?_, pencil_height hd ha h1 h2⟩
  · change specialize n t R = 0 at hr
    change specialize n t S = 0 at hs
    change specialize n t _ = 0
    rw [map_add, map_nsmul, hr, hs, smul_zero, add_zero]
  · have := hR.output
    have := hS.output
    exact (natDegree_add_le _ _).trans (max_le (by omega)
      ((natDegree_smul_le _ _).trans (by omega)))
  · exact pencil_order hd hR.output hS.output (resultant_order_bound hR hS _ _) hk

theorem exceptional_curve_of_build {n u : ℕ} {t : ℤ} {G : Bi} (hc : Candidate n t)
    (ha : BuildPair n t) (hg : G ≠ 0) (hd : TotalDegreeLE G u) (hm : mass G ≤ 2^u)
    (hn : (cutoff u:ℝ) ≤ Real.logb 2 n) : value G n t ≠ 0 :=
  exceptional_curve_of_pair hc ha.toPairConstruction hg hd hm hn

theorem first_inequality_of_build {G : Bi} {n : ℕ} {t : ℤ} (hc : Candidate n t)
    (ha : BuildPair n t) (sel : SelectMember) (hg : G ≠ 0) (hd : 0 < G.natDegree)
    (hv : value G n t = 0) :
    Real.logb 2 n ≤ 2^17 * (G.natDegree : ℝ)^2 * Real.logb 2 (2*G.natDegree)
      + 18*G.natDegree * Real.logb 2 (height G) :=
  first_inequality_of_construction hc (ha.toConstruction sel) hg hd hv

end A066023.OutputDegree
