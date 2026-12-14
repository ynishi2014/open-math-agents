import A066023OutputDegree

/-! Small simultaneous avoidance by successive coordinate changes. -/

noncomputable section
open Finset
namespace A066023.OutputDegree

variable {α K ι : Type} [Field K] [CharZero K] [Fintype ι]

theorem avoid_scalar (s : Finset α) (u v : α → K)
    (h : ∀ a ∈ s, u a ≠ 0 ∨ v a ≠ 0) :
    ∃ m : ℕ, m ≤ s.card ∧ ∀ a ∈ s, u a + m * v a ≠ 0 := by
  classical
  by_contra! hn
  have hx (m : Fin (s.card+1)) : ∃ a : s, u a + m.val * v a = 0 := by
    obtain ⟨a,ha,he⟩ := hn m.val (by omega)
    exact ⟨⟨a,ha⟩,he⟩
  choose f hf using hx
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hi := hf i
  rw [he] at hi
  have hh := sub_eq_zero.mpr (hi.trans (hf j).symm)
  rw [add_sub_add_left_eq_sub, ← sub_mul] at hh
  have hv := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (by
    exact_mod_cast (show i.val ≠ j.val from fun e => hij (Fin.ext e))))
  rw [hv,mul_zero,add_zero] at hi
  exact ((h _ (f j).property).resolve_right (not_not.mpr hv)) hi

theorem avoid_family (s : Finset α) (f : α → Bi →ₗ[ℤ] K) (R : ι → Bi)
    (h : ∀ a ∈ s, ∃ i, f a (R i) ≠ 0) :
    ∃ c : ι → ℤ, (∀ i, (c i).natAbs ≤ s.card^2) ∧
      ∀ a ∈ s, f a (∑ i, c i • R i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,he⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    obtain ⟨i,hi⟩ := h a (mem_insert_self ..)
    let P := ∑ j, c j • R j
    obtain ⟨m,hm,hm'⟩ := avoid_scalar (insert a s) (fun x => f x P) (fun x => f x (R i))
      (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact Or.inr hi
        · exact Or.inl (he x hx))
    refine ⟨fun j => c j + if j = i then (m:ℤ) else 0,?_,?_⟩
    · intro j
      apply (Int.natAbs_add_le ..).trans
      rw [card_insert_of_notMem ha] at hm ⊢
      have := hc j
      split <;> simp only [Int.natAbs_natCast,Int.natAbs_zero] <;> nlinarith
    intro x hx
    have he' : ∑ j, (c j + if j = i then (m:ℤ) else 0) • R j = P + (m:ℤ) • R i := by
      simp [add_smul,sum_add_distrib,ite_smul,P]
    rw [he',map_add,map_smul,zsmul_eq_mul,Int.cast_natCast]
    exact hm' x hx

end A066023.OutputDegree

