import A066023OutputCommon

/-! Divide the residual family by its full integral gcd. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {ι : Type} [Fintype ι] {n b w : ℕ} {t : ℤ} {P Q : Bi}

def JointlyPrimitive (R : ι → Bi) : Prop := ∀ U : Bi, (∀ i, U ∣ R i) → IsUnit U

theorem divide_family [Nonempty ι] (V : ι → Bi) (hn : ∃ i, V i ≠ 0) :
    ∃ U : Bi, U ≠ 0 ∧ ∃ R : ι → Bi, (∀ i, V i = U * R i) ∧ JointlyPrimitive R := by
  obtain ⟨R,he,hr⟩ := Finset.extract_gcd V univ_nonempty
  refine ⟨univ.gcd V,?_,R,fun i => he i (mem_univ i),?_⟩
  · obtain ⟨i,hi⟩ := hn
    exact fun hz => hi (gcd_eq_zero_iff.mp hz i (mem_univ i))
  intro U hu
  exact isUnit_of_dvd_one (hr ▸ (dvd_gcd (s := univ) (f := R) (fun i _ => hu i)))

theorem JointlyPrimitive.pos_degree {R : ι → Bi} (h : JointlyPrimitive R)
    (hv : ∀ i, value (R i) n t = 0) : ∃ i, 0 < (R i).natDegree := by
  by_contra! hz
  apply not_isUnit_of_natDegree_pos (X - C (n : ℤ)) (by rw [natDegree_X_sub_C]; decide)
  apply isUnit_C.mp
  apply h
  intro i
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hz i))
  have hh := hv i
  rw [he, value, eval₂_C,coe_evalRingHom] at hh
  rw [he]
  exact map_dvd C (dvd_iff_isRoot.mpr hh)

theorem height_scale (P : Bi) {z : ℤ} (hz : z ≠ 0) : height P ≤ height (C (C z) * P) := by
  apply Finset.sup_le
  intro j _
  apply Finset.sup_le
  intro i _
  apply le_trans _ (coeff_le_height _ i j)
  rw [coeff_C_mul,coeff_C_mul,Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hz)

theorem low_quotient {U L : Bi} {z : ℤ} {k : ℕ}
    (hu : U ≠ 0) (he : U = L * C (C z)) (hl : LowProduct k L) (hz : z ≠ 0) (hk : k ≤ wt U)
    (hc : Candidate n t) (hv : value (U * P) n t = 0) (hw : WeightLE (U*P) w) :
    value P n t = 0 ∧ WeightLE P w ∧ height P ≤ 2^(4*w) * height (U*P) := by
  by_cases hp : P = 0
  · subst P
    simp [value,WeightLE,height]
  have ht := hw.bound
  rw [wt_mul hu hp] at ht
  refine ⟨?_,(weight_wt P).mono (by omega),?_⟩
  · rw [he,mul_assoc] at hv
    have hf := hl.cancel hc hv
    change specialize n t (C (C z) * P) = 0 at hf
    rw [map_mul, show specialize n t (C (C z)) = z by simp [specialize]] at hf
    exact (mul_eq_zero.mp hf).resolve_left hz
  rw [he,mul_right_comm]
  exact (hl.quotient_height (weight_wt P) (by omega : k + wt P ≤ w)).trans
    (Nat.mul_le_mul_left _ (by rw [mul_comm (L*P) (C (C z))]; exact height_scale (L*P) hz))


def ResidualFamily (S : Finset ℕ) (n : ℕ) (t : ℤ) (b B : ℕ) : Prop :=
  ∃ (V : Fin (b+4) → Bi) (D : Bi) (c : Fin (b+4) → ℤ), LinearIndependent ℤ V ∧
    ∀ i, let P := V i - c i • D
         P ∈ conditions S ^ b ∧ value P n t = 0 ∧ WeightLE P (6*b+2) ∧
           P.natDegree ≤ 3*b ∧ height P ≤ B

def QuotientFamily (n : ℕ) (t : ℤ) (b B : ℕ) : Prop :=
  ∃ R : Fin (b+4) → Bi, JointlyPrimitive R ∧ ∀ i, value (R i) n t = 0 ∧
    WeightLE (R i) (6*b+2) ∧ (R i).natDegree ≤ 3*b ∧ height (R i) ≤ B

theorem residual_nonzero {V : Fin (b+4) → Bi} (hv : LinearIndependent ℤ V)
    (D : Bi) (c : Fin (b+4) → ℤ) : ∃ i, V i - c i • D ≠ 0 := by
  by_contra! h
  have hi : LinearIndependent ℤ c := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp hv g
    simp_rw [fun i => sub_eq_zero.mp (h i), ← smul_assoc]
    rw [← sum_smul,hg,zero_smul]
  have h' := hi.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_self] at h'
  omega

theorem ResidualFamily.quotient {S : Finset ℕ} {B : ℕ} (hs : S ⊆ range 7)
    (hc : S.card = 3) (hh : ∃ i ∈ S, 4 ≤ i) (hn : Candidate n t)
    (h : ResidualFamily S n t b B) : QuotientFamily n t b (2^(4*(6*b+2)) * B) := by
  obtain ⟨V,D,c,hv,h⟩ := h
  obtain ⟨U,hu,R,he,hr⟩ := divide_family _ (residual_nonzero hv D c)
  obtain ⟨k,hk,L,z,hl,hz,he'⟩ := common_low hs hc hh hv D c (fun i => (h i).1)
    (fun i => (h i).2.2.1) hu (fun i => ⟨R i,he i⟩)
  refine ⟨R,hr,?_⟩
  intro i
  obtain ⟨_,h₀,h₁,h₂,h₃⟩ := h i
  rw [he i] at h₀ h₁ h₂ h₃
  obtain ⟨hv',hw,ht⟩ := low_quotient hu he' hl hz hk hn h₀ h₁
  refine ⟨hv',hw,?_,ht.trans (Nat.mul_le_mul_left _ h₃)⟩
  by_cases hR : R i = 0
  · simp [hR]
  rw [natDegree_mul hu hR] at h₂
  omega

end A066023.OutputDegree

