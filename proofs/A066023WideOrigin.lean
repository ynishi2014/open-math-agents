import A066023WideMove

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u l : L} (D : WideData g h u)

def wideGenerator (b : ℕ) : Fin 6 :=
  if b = 2 then 5 else if b = 3 then 1 else 2

theorem WideData.stable {R : ℝ} {s j : Fin 6} (hs : s ∈ D.group R 0)
    (hj : j ∈ D.group R 0) : exponentMul s j ∈ D.group R 0 := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have c := curve_isometry D.pu D.A s j 0
  rw [show exponentMul s 0 = s from (by decide : ∀ i, exponentMul i 0 = i) s] at c
  exact (curve_ultra _ (D.c s) _).trans (max_le
    (c.le.trans (Finset.mem_filter.mp hj).2) (Finset.mem_filter.mp hs).2)

set_option maxHeartbeats 1000000 in
theorem WideData.generator {R : ℝ} (two : 2 ≤ (D.group R 0).card) :
    wideGenerator (D.group R 0).card ∈ D.group R 0 := by
  have table : ∀ s ∈ (Finset.univ : Finset (Fin 6)).powerset, 2 ≤ s.card →
      (∀ i ∈ s, ∀ j ∈ s, exponentMul i j ∈ s) → wideGenerator s.card ∈ s := by
    decide +kernel
  exact table _ (Finset.mem_powerset.mpr (Finset.subset_univ _)) two
    (fun _ hi _ hj => D.stable hi hj)

theorem wide_nat_norm {m : ℕ} (pos : 0 < m) (lt : m < 7) : ‖(m:L)‖ = 1 := by
  apply le_antisymm (norm_natCast_le_one _ _)
  by_contra! h
  have z : curveRed (m:CurveO) = 0 := (curveRed_zero _).mpr (by rw [map_natCast]; exact h)
  rw [map_natCast,CharP.cast_eq_zero_iff CurveResidue 7] at z
  omega

theorem WideData.origin {R : ℝ} (pr : 0 ≤ R) {s : Fin 6} (hs : s ∈ D.group R 0)
    (σ : L ≃ₐ[ℚ] L) (su : σ u = u^(s.val+1)) :
    ∃ c : L, c ∈ ℚ⟮u⟯ ∧ σ c = c ∧ ‖c-D.c 0‖ ≤ R := by
  let T := D.group R 0
  let c := (∑ j ∈ T, D.c j) / (T.card:L)
  refine ⟨c,div_mem (sum_mem fun j _ => curve_centers_mem _ j _) (natCast_mem _ _),?_,?_⟩
  · have same : T.image (exponentMul s) = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact D.stable hs hj
      · rw [Finset.card_image_of_injective _ (fun _ _ => exponent_injective s _ _)]
    unfold c
    rw [map_div₀,map_natCast,map_sum]
    congr 1
    simp only [WideData.c,curve_centers_rotate D.pu D.A s σ su]
    rw [←Finset.sum_image (f := curveCenters D.A u)
      (show Set.InjOn (exponentMul s) T from fun _ _ _ _ => exponent_injective s _ _),same]
  · have pos : 0 < T.card := D.group_pos _ pr _
    have size : T.card < 7 := (Finset.card_le_univ T).trans_lt (by simp)
    have eq : c-D.c 0 = (∑ j ∈ T, (D.c j-D.c 0))/(T.card:L) := by
      unfold c; rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
        sub_div,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')]
    rw [eq,norm_div,wide_nat_norm pos size,div_one]
    apply norm_sum_le_of_forall_le_of_nonneg pr
    intro j hj
    exact (Finset.mem_filter.mp hj).2


end
end A066023.Parametric
