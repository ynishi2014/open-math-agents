import Mathlib

/-! The dimension comparison for the two-layer construction.
All maps and spans in this module are over the rationals. -/

open Module Submodule
namespace A066023.OutputDegree

variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem rank_after_subtraction {r : ℕ} {q : Fin (r+1) → V}
    (hq : LinearIndependent ℚ q) (u : V) (c : Fin (r+1) → ℚ) :
    r ≤ finrank ℚ (span ℚ (Set.range fun i => q i - c i • u)) := by
  classical
  let A := span ℚ (Set.range fun i => q i - c i • u)
  let B := span ℚ ({u} : Set V)
  have ha : span ℚ (Set.range q) ≤ A ⊔ B := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_sup.mpr ⟨q i - c i • u, subset_span (Set.mem_range_self i),
      c i • u, B.smul_mem _ (subset_span (Set.mem_singleton _)), sub_add_cancel _ _⟩
  have hb : finrank ℚ B ≤ 1 := by
    simpa [B] using finrank_span_le_card (R := ℚ) ({u} : Set V)
  let : Module.Finite ℚ A := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let : Module.Finite ℚ B := Module.Finite.span_of_finite ℚ (Set.finite_singleton _)
  have hs := finrank_mono ha
  rw [finrank_span_eq_card hq, Fintype.card_fin] at hs
  have ht := finrank_sup_add_finrank_inf_eq A B
  change r ≤ finrank ℚ A
  omega

/-- Each step kills at most one direction. Membership in the next space is
needed only for elements on which the current scalar observation vanishes. -/
theorem rank_of_steps {r : ℕ} (A : Submodule ℚ V) (S : ℕ → Set V)
    (f : Fin r → V →ₗ[ℚ] ℚ) (h₀ : ∀ x ∈ A, x ∈ S 0)
    (hs : ∀ i : Fin r, ∀ x ∈ S i.val, f i x = 0 → x ∈ S (i.val+1))
    (he : ∀ x ∈ S r, x = 0) : finrank ℚ A ≤ r := by
  let F : A →ₗ[ℚ] (Fin r → ℚ) := LinearMap.pi fun i => (f i).comp A.subtype
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have h (m : ℕ) (hm : m ≤ r) : x.val ∈ S m := by
      induction m with
      | zero => exact h₀ _ x.property
      | succ m ih => exact hs ⟨m,hm⟩ _ (ih (by omega)) (congrFun hx ⟨m,hm⟩)
    exact Subtype.ext (he _ (h r le_rfl))
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem no_small_space {b : ℕ} {q : Fin (b+4) → V}
    (hq : LinearIndependent ℚ q) (u : V) (c : Fin (b+4) → ℚ)
    (S : ℕ → Set V) (f : Fin (b+2) → V →ₗ[ℚ] ℚ)
    (h₀ : ∀ x ∈ span ℚ (Set.range fun i => q i - c i • u), x ∈ S 0)
    (hs : ∀ i : Fin (b+2), ∀ x ∈ S i.val, f i x = 0 → x ∈ S (i.val+1))
    (he : ∀ x ∈ S (b+2), x = 0) : False :=
  (Nat.not_succ_le_self (b+2)) ((rank_after_subtraction (r := b+3) hq u c).trans
    (rank_of_steps _ S f h₀ hs he))

end A066023.OutputDegree
