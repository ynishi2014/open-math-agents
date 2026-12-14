import A066023OutputProbes

/-! The integer rank comparison after subtraction of scalar multiples
of one fixed polynomial, followed by division by one common factor. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {S : Finset ℕ} {a : ℕ → ℕ} {w b : ℕ}
variable {ι : Type} [Fintype ι] {P : ι → Bi}

theorem WeightLE.combination (hw : ∀ i, WeightLE (P i) w) (c : ι → ℤ) :
    WeightLE (∑ i, c i • P i) w := by
  intro j _ k hk
  by_contra h
  apply mem_support_iff.mp hk
  rw [finsetSum_coeff,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_smul,coeff_smul]
  have hz : ((P i).coeff j).coeff k = 0 := by
    by_contra he
    have hn : (P i).coeff j ≠ 0 := fun e => he (by rw [e,coeff_zero])
    exact h (hw i j (mem_support_iff.mpr hn) k (mem_support_iff.mpr he))
  rw [hz,smul_zero]

theorem Jets.combination (hj : ∀ i, Jets (P i) S a) (c : ι → ℤ) :
    Jets (∑ i, c i • P i) S a := by
  intro j h
  change (∑ i, c i • P i) ∈ jetIdeal j (a j)
  apply Submodule.sum_mem
  intro i _
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (hj i j h)

theorem jets_rank (hs : S ⊆ range 7) (hc : S.card = 3)
    (hh : ∃ i ∈ S, 4 ≤ i) (ha : ∀ i ∈ S, a i ≤ b)
    (V : Submodule ℤ Bi) (hj : ∀ p ∈ V, Jets p S a)
    (hw : ∀ p ∈ V, WeightLE p (2*(∑ i ∈ S, a i)+1)) :
    Module.finrank ℤ V ≤ b+2 := by
  obtain ⟨f,hf⟩ := jets_probes hs hc hh ha
  let g : V →ₗ[ℤ] (Fin (b+2) → ℤ) := LinearMap.pi (fun i => (f i).comp V.subtype)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    exact Subtype.ext (hf _ (hj _ x.property) (hw _ x.property) (congrFun hx))
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem jets_rank_contradiction (hs : S ⊆ range 7) (hc : S.card = 3)
    (hh : ∃ i ∈ S, 4 ≤ i) (ha : ∀ i ∈ S, a i ≤ b)
    {V Q : Fin (b+4) → Bi} (hv : LinearIndependent ℤ V)
    (U D : Bi) (c : Fin (b+4) → ℤ) (he : ∀ i, V i - c i • D = U * Q i)
    (hj : ∀ i, Jets (Q i) S a)
    (hw : ∀ i, WeightLE (Q i) (2*(∑ j ∈ S, a j)+1)) : False := by
  obtain ⟨f,hf⟩ := jets_probes hs hc hh ha
  let v : Fin (b+4) → Fin (b+3) → ℤ := fun i => Fin.cons (c i) (fun j => f j (Q i))
  have hi : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have hz : ∑ i, g i • c i = 0 := by
      simpa [v,Finset.sum_apply] using congrFun hg 0
    have hq : ∑ i, g i • Q i = 0 := by
      apply hf _ (Jets.combination hj g) (WeightLE.combination hw g)
      intro j
      rw [map_sum]
      simp only [map_smul]
      simpa [v,Finset.sum_apply] using congrFun hg j.succ
    apply Fintype.linearIndependent_iff.mp hv g
    calc
      _ = ∑ i, (U * (g i • Q i) + (g i • c i) • D) := by
        apply sum_congr rfl
        intro i _
        rw [sub_eq_iff_eq_add.mp (he i), smul_add, mul_smul_comm, smul_assoc]
      _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← sum_smul, hq, hz, mul_zero, zero_smul, add_zero]
  have h := hi.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
  omega

end A066023.OutputDegree

