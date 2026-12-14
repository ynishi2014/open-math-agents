import A066023CurvePoints

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical

def insideRoots (s : Multiset L) (c : L) (R : ℝ) :=
  s.filter (fun x => ‖x-c‖ ≤ R)

private theorem count_inside {c : Fin 6 → L} {R : ℝ}
    (sep : ∀ i j, i ≠ j → R < ‖c i - c j‖) (s : Multiset L) :
    ∑ i, (insideRoots s (c i) R).card ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [insideRoots]
  | @cons x s ih =>
    have add (i : Fin 6) : (insideRoots (x ::ₘ s) (c i) R).card =
        (insideRoots s (c i) R).card + if ‖x-c i‖ ≤ R then 1 else 0 := by
      by_cases h : ‖x-c i‖ ≤ R <;> simp [insideRoots,h]
    simp only [add,Finset.sum_add_distrib,Multiset.card_cons]
    apply Nat.add_le_add ih
    by_cases hit : ∃ i, ‖x-c i‖ ≤ R
    · obtain ⟨i,hi⟩ := hit
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ ne
        have no : ¬ ‖x-c j‖ ≤ R := by
          intro hj
          rw [norm_sub_rev] at hj
          exact (sep j i ne).not_ge ((curve_ultra _ x _).trans (max_le hj hi))
        simp [no]
      · simp
    · push Not at hit
      simp [not_le.mpr (hit _)]

theorem curve_sparse_disk {c : Fin 6 → L} {R : ℝ}
    (sep : ∀ i j, i ≠ j → R < ‖c i - c j‖) {P : L[X]} (small : P.natDegree < 18) :
    ∃ i, (insideRoots P.roots (c i) R).card ≤ 2 := by
  by_contra! no
  have lb : ∑ _ : Fin 6, 3 ≤ ∑ i, (insideRoots P.roots (c i) R).card :=
    Finset.sum_le_sum (fun i _ => no i)
  have h := lb.trans ((count_inside sep _).trans (card_roots' _))
  norm_num at h
  omega

theorem curve_one_inside {c : Fin 6 → L} {R : ℝ} (pos : 0 < R)
    (sep : ∀ i j, i ≠ j → R < ‖c i - c j‖) (i : Fin 6) :
    (insideRoots (Finset.univ.val.map c) (c i) R).card = 1 := by
  have iff (j) : ‖c j-c i‖ ≤ R ↔ j = i := by
    constructor
    · intro hj
      by_contra ne
      exact (sep j i ne).not_ge hj
    · rintro rfl
      simpa using pos.le
  unfold insideRoots
  rw [Multiset.filter_map,Multiset.card_map]
  simp [iff]
  change (Finset.univ.filter (fun x => x = i)).card = 1
  rw [show Finset.univ.filter (fun x => x = i) = {i} by ext; simp,Finset.card_singleton]

/-- Freeze the factors outside a disk at the center. At points of bounded
output the resulting polynomial agrees to strictly better precision than
the bound. The degree is the number of roots in the disk. -/
theorem curve_freeze (P : L[X]) (c : L) (R : ℝ) :
    ∃ Q : L[X], Q.natDegree ≤ (insideRoots P.roots c R).card ∧
      ∀ x : L, ‖x-c‖ ≤ R → ∀ d : ℝ, 0 < d → ‖P.eval x‖ ≤ d →
        ‖P.eval x - Q.eval x‖ < d := by
  let s := insideRoots P.roots c R
  let f := P.roots.filter (fun x => ¬ ‖x-c‖ ≤ R)
  have split : s + f = P.roots := Multiset.filter_add_not _ _
  let near := (s.map fun t => X-C t).prod
  let far (x : L) := (f.map (fun t => x-t)).prod
  let Q := C (P.leadingCoeff * far c) * near
  refine ⟨Q,?_,?_⟩
  · apply (natDegree_C_mul_le ..).trans
    change near.natDegree ≤ s.card
    unfold near
    clear split
    generalize s = m
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons t m ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
      apply (natDegree_mul_le ..).trans
      rw [natDegree_X_sub_C,add_comm]; omega
  · intro x hx d hd hval
    have ch := curve_near_prod x c f (by
      intro t ht
      have hh := (Multiset.mem_filter.mp ht).2
      rw [norm_sub_rev c t]
      exact hx.trans_lt (lt_of_not_ge hh))
    have ph : P.eval x = (P.leadingCoeff * near.eval x) * far x := by
      rw [(IsAlgClosed.splits P).eval_eq_prod_roots,←split,Multiset.map_add,Multiset.prod_add]
      simp [near,far,eval_multiset_prod,mul_assoc]
    have qh : Q.eval x = (P.leadingCoeff * near.eval x) * far c := by
      unfold Q; rw [eval_mul,eval_C]; ring
    have same : ‖far x‖ = ‖far c‖ := by
      simpa only [sub_add_cancel,max_eq_right ch.le] using norm_add_eq_max_of_norm_ne_norm ch.ne
    rw [ph,qh,←mul_sub,norm_mul]
    rw [ph,norm_mul,same] at hval
    rcases (norm_nonneg (P.leadingCoeff * near.eval x)).eq_or_lt with eq|pos
    · rw [←eq,zero_mul]; exact hd
    · exact (mul_lt_mul_of_pos_left ch pos).trans_le hval

end
end A066023.Parametric
