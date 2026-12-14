import A066023OutputWeightLower

/-! Weight (1,2) via the largest T-index on the top layer. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {P Q : Bi} {w v : ℕ}

def wt (P : Bi) : ℕ := P.support.sup fun j => (P.coeff j).natDegree + 2*j

theorem WeightLE.bound (h : WeightLE P w) : wt P ≤ w :=
  Finset.sup_le (fun _ hj => h.coeff (mem_support_iff.mp hj))

theorem weight_wt (P : Bi) : WeightLE P (wt P) :=
  WeightLE.of_coeff fun _ hj => Finset.le_sup
    (f := fun j => (P.coeff j).natDegree + 2*j) (mem_support_iff.mpr hj)

theorem wt_max (h : P ≠ 0) :
    ∃ j, P.coeff j ≠ 0 ∧ (P.coeff j).natDegree + 2*j = wt P ∧
      ∀ m, P.coeff m ≠ 0 → j < m → (P.coeff m).natDegree + 2*m < wt P := by
  let A := P.support.filter fun j => (P.coeff j).natDegree + 2*j = wt P
  have hn : A.Nonempty := by
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr h)
        (fun j => (P.coeff j).natDegree + 2*j)
    exact ⟨j,mem_filter.mpr ⟨hj,he.symm⟩⟩
  obtain ⟨hj,he⟩ := mem_filter.mp (A.max'_mem hn)
  refine ⟨A.max' hn,mem_support_iff.mp hj,he,?_⟩
  intro m hm hlt
  exact lt_of_le_of_ne ((weight_wt P).coeff hm) fun he' =>
    hlt.not_ge (le_max' A m (mem_filter.mpr ⟨mem_support_iff.mpr hm,he'⟩))

theorem WeightLE.mul (hp : WeightLE P w) (hq : WeightLE Q v) : WeightLE (P*Q) (w+v) := by
  intro j _ i hi
  have hn := mem_support_iff.mp hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => P.coeff a * Q.coeff b), finsetSum_coeff] at hn
  obtain ⟨m,hm,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h1 : P.coeff m ≠ 0 := fun e => he (by simp [e])
  have h2 : Q.coeff (j-m) ≠ 0 := fun e => he (by simp [e])
  have h3 := (le_natDegree_of_ne_zero he).trans (natDegree_mul_le ..)
  have := mem_range.mp hm
  have := hp.coeff h1
  have := hq.coeff h2
  omega

theorem wt_mul (hp : P ≠ 0) (hq : Q ≠ 0) : wt (P*Q) = wt P + wt Q := by
  apply le_antisymm ((weight_wt P).mul (weight_wt Q)).bound
  obtain ⟨u,hu,he,hl⟩ := wt_max hp
  obtain ⟨v,hv,hf,hr⟩ := wt_max hq
  let k := (P.coeff u).natDegree + (Q.coeff v).natDegree
  have hh : ((P*Q).coeff (u+v)).coeff k ≠ 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => P.coeff a * Q.coeff b), finsetSum_coeff,
      sum_eq_single_of_mem u (mem_range.mpr (by omega))]
    · rw [show u+v-u = v by omega, show k = (P.coeff u * Q.coeff v).natDegree from
        (natDegree_mul hu hv).symm, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (mul_ne_zero hu hv)
    intro m hm hne
    have := mem_range.mp hm
    by_cases ha : P.coeff m = 0
    · simp [ha]
    by_cases hb : Q.coeff (u+v-m) = 0
    · simp [hb]
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    dsimp [k]
    rcases lt_or_gt_of_ne hne with h | h
    · have := (weight_wt P).coeff ha
      have := hr _ hb (by omega)
      omega
    · have := hl _ ha h
      have := (weight_wt Q).coeff hb
      omega
  have hne : (P*Q).coeff (u+v) ≠ 0 := fun e => hh (by rw [e,coeff_zero])
  have h := weight_wt (P*Q) _ (mem_support_iff.mpr hne) _ (mem_support_iff.mpr hh)
  unfold k at h
  omega


theorem wt_zero_form (hw : WeightLE P 0) :
    P = C (C ((P.coeff 0).coeff 0)) := by
  have h₁ : P.natDegree = 0 := by have := hw.output; omega
  have h₂ : (P.coeff 0).natDegree = 0 := by
    by_cases h : P.coeff 0 = 0
    · simp [h]
    have := hw.coeff h
    omega
  exact (eq_C_of_natDegree_eq_zero h₁).trans (congrArg C (eq_C_of_natDegree_eq_zero h₂))

theorem WeightLE.eval_mark {i : ℕ} (hi : i ≤ 3) (hw : WeightLE P w) :
    (P.eval (sPoly i)).natDegree ≤ w := by
  have h : (sPoly i).natDegree ≤ 2 := by
    by_cases h₀ : i = 0
    · simp [h₀,sPoly]
    rw [mark_degree (by omega)]
    omega
  rw [eval_eq_sum,Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_mul_le ..).trans
  rw [natDegree_pow, Nat.mul_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right j h) _).trans
    (hw.coeff (mem_support_iff.mp hj))

end A066023.OutputDegree

