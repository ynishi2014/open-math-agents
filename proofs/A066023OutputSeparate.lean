import A066023OutputQuotient
import A066023OutputAvoid

/-! Passage to the fraction field and avoidance of the roots of one member. -/

noncomputable section
open Polynomial Finset IsLocalization
open scoped nonZeroDivisors
namespace A066023.OutputDegree

abbrev InputField := FractionRing ℤ[X]
abbrev RootField := AlgebraicClosure InputField
abbrev toInput := algebraMap ℤ[X] InputField

variable {ι : Type} {R : ι → Bi}

theorem JointlyPrimitive.unit_over_field (h : JointlyPrimitive R) {p : InputField[X]}
    (hp : p ≠ 0) (hd : ∀ i, p ∣ (R i).map toInput) : IsUnit p := by
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℤ[X]) hp
  apply h
  intro i
  let g := integerNormalization ℤ[X]⁰ p
  apply (isPrimitive_primPart g).dvd_of_fraction_map_dvd_fraction_map (K := InputField)
  have he : g.primPart ∣ g := by
    exact ⟨C g.content, g.eq_C_content_mul_primPart.trans (mul_comm ..)⟩
  apply (Polynomial.map_dvd toInput he).trans
  obtain ⟨a,ha,hg⟩ := integerNormalization_spec ℤ[X]⁰ p
  change g.map toInput = _ at hg
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hg
  rw [hg]
  have hn : toInput a ≠ 0 := (_root_.map_ne_zero_iff toInput
    (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero ha)
  have hu : IsUnit (C (toInput a)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)
  simpa only [one_mul] using mul_dvd_mul (hu.dvd : C (toInput a) ∣ (1 : InputField[X])) (hd i)

def rootEval (x : RootField) : Bi →ₗ[ℤ] RootField :=
  ((aeval (R := InputField) x).toRingHom.comp
    (Polynomial.mapRingHom toInput)).toAddMonoidHom.toIntLinearMap

theorem JointlyPrimitive.separate (h : JointlyPrimitive R)
    (j : ι) (hj : R j ≠ 0) (x : RootField) : ∃ i, rootEval x (R i) ≠ 0 := by
  by_contra! hz
  have hd (i : ι) : minpoly InputField x ∣ (R i).map toInput := minpoly.dvd _ x (hz i)
  have hn := (Polynomial.map_ne_zero_iff (IsFractionRing.injective ℤ[X] InputField)).mpr hj
  exact minpoly.not_isUnit InputField x (h.unit_over_field (ne_zero_of_dvd_ne_zero hn (hd j)) hd)

theorem JointlyPrimitive.resultant [Fintype ι] (h : JointlyPrimitive R)
    (j : ι) (hj : R j ≠ 0) :
    ∃ c : ι → ℤ, (∀ i, (c i).natAbs ≤ (R j).natDegree^2) ∧
      (R j).resultant (∑ i, c i • R i) ≠ 0 := by
  classical
  let P := (R j).map toInput
  let s := (P.aroots RootField).toFinset
  have ht := IsFractionRing.injective ℤ[X] InputField
  have hn : P ≠ 0 := (Polynomial.map_ne_zero_iff ht).mpr hj
  have hc : s.card ≤ (R j).natDegree := by
    apply (Multiset.toFinset_card_le _).trans
    unfold aroots
    apply (card_roots' _).trans
    rw [natDegree_map]
    exact natDegree_map_le
  obtain ⟨c,hc',he⟩ := avoid_family s rootEval R (fun x _ => h.separate j hj x)
  refine ⟨c,fun i => (hc' i).trans (Nat.pow_le_pow_left hc _),?_⟩
  let Q := ∑ i, c i • R i
  have hu : IsCoprime P (Q.map toInput) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed InputField RootField _ _).mpr
    intro x
    by_cases hx : aeval x P = 0
    · exact Or.inr (he x (Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hn,hx⟩)))
    · exact Or.inl hx
  have hr := resultant_ne_zero _ _ hu
  change (R j).resultant Q ≠ 0
  unfold P at hr
  rw [resultant_map_map, natDegree_map_eq_of_injective ht, natDegree_map_eq_of_injective ht] at hr
  exact fun hz => hr (by rw [hz,map_zero])

end A066023.OutputDegree

