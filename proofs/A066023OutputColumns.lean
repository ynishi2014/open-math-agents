import A066023OutputExchange

/-! Shifted coefficient columns, with T in the rows and X in the entries. -/

noncomputable section
open Polynomial Matrix Finset
namespace A066023.OutputDegree

variable {N : ℕ}

def Shifted (P : Bi) (v : Fin N → ℤ[X]) : Prop :=
  ∃ a : ℕ, a + P.natDegree < N ∧ ∀ i, v i = (X^a * P).coeff i.val

def Annihilated (n : ℕ) (t : ℤ) (v : Fin N → ℤ[X]) : Prop :=
  (∑ i, t^i.val * (v i).eval (n:ℤ)) = 0

theorem Shifted.bound {P : Bi} {v : Fin N → ℤ[X]} (h : Shifted P v) (i : Fin N) (l : ℕ) :
    ((v i).coeff l).natAbs ≤ height P := by
  obtain ⟨a,_,he⟩ := h
  rw [he, coeff_X_pow_mul']
  split_ifs
  · exact coeff_le_height _ _ _
  · simp

theorem Shifted.vanish {P : Bi} {n : ℕ} {t : ℤ} {v : Fin N → ℤ[X]} (h : Shifted P v)
    (hv : value P n t = 0) : Annihilated n t v := by
  obtain ⟨a,ha,he⟩ := h
  have hd : (X^a * P).natDegree < N :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; exact ha)
  have hz : value (X^a * P) n t = 0 := by
    unfold value at *
    rw [eval₂_mul, hv, mul_zero]
  rw [value, eval₂_eq_sum_range' _ hd, ← Fin.sum_univ_eq_sum_range] at hz
  unfold Annihilated
  simpa only [he, coe_evalRingHom, mul_comm] using hz

theorem annihilated_det {M : Sq N} {n : ℕ} {t : ℤ} (hN : 0 < N)
    (h : ∀ j, Annihilated n t (M.col j)) : M.det.eval (n:ℤ) = 0 := by
  change evalRingHom (n:ℤ) M.det = 0
  rw [RingHom.map_det]
  by_contra hn
  have hv : (fun i : Fin N => t^i.val) ᵥ* (evalRingHom (n:ℤ)).mapMatrix M = 0 := by
    funext j
    exact h j
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hn hv
  have := congrFun hz ⟨0,hN⟩
  simp at this

theorem shifted_of_entry {P : Bi} {a : ℕ} {v : Fin N → ℤ[X]} (ha : a + P.natDegree < N)
    (he : ∀ i : Fin N, v i = if i.val ∈ Set.Icc a (a+P.natDegree)
      then P.coeff (i.val-a) else 0) : Shifted P v := by
  refine ⟨a,ha,fun i => ?_⟩
  rw [he, coeff_X_pow_mul']
  simp only [Set.mem_Icc]
  split_ifs <;> first | rfl | omega | (symm; exact coeff_eq_zero_of_natDegree_lt (by omega))

theorem sylvester_columns (R S : Bi) (j : Fin (R.natDegree + S.natDegree)) :
    let v := (sylvester R S R.natDegree S.natDegree).col j
    Shifted R v ∨ Shifted S v := by
  induction j using Fin.addCases with
  | left j =>
    right
    apply shifted_of_entry (a := j.val) (by omega)
    intro i
    simp only [col_apply, sylvester, of_apply, Fin.addCases_left]
  | right j =>
    left
    apply shifted_of_entry (a := j.val) (by omega)
    intro i
    simp only [col_apply, sylvester, of_apply, Fin.addCases_right]

theorem initial_matrix {P : Bi} (hp : ∃ j, (P.coeff j).coeff 0 ≠ 0) (m : ℕ) :
    ∃ (A : Sq m) (s : Finset (Fin m)), s.card = m - (m-P.natDegree) ∧
      A.det ≠ 0 ∧ A.det.natTrailingDegree = 0 ∧ ∀ j ∉ s, Shifted P (A.col j) := by
  classical
  let a := Nat.find hp
  have ha : (P.coeff a).coeff 0 ≠ 0 := Nat.find_spec hp
  have hb : a ≤ P.natDegree := le_natDegree_of_ne_zero (by
    intro h
    exact ha (by rw [h,coeff_zero]))
  let f : Fin (m-P.natDegree) → Fin m := fun i => ⟨a+i.val,by omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have := congrArg Fin.val h
    simp [f] at this
    exact Fin.ext this
  let s := (univ.image f)ᶜ
  have hgood (j : Fin m) (h : j ∉ s) : a ≤ j.val ∧ j.val-a+P.natDegree < m := by
    have hj : j ∈ univ.image f := by simpa [s] using h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    simp only [f]
    omega
  let A : Sq m := Matrix.of fun i j => if j ∈ s then (if i = j then 1 else 0)
    else (X^(j.val-a)*P).coeff i.val
  let B := (evalRingHom (0:ℤ)).mapMatrix A
  have entry (i j : Fin m) : B i j = (A i j).coeff 0 := by
    change (A i j).eval 0 = _
    exact (coeff_zero_eq_eval_zero _).symm
  have hl : B.IsLowerTriangular := by
    intro i j h
    change i < j at h
    rw [entry]
    simp only [A, of_apply]
    split_ifs with hs hij
    · exact (h.ne hij).elim
    · simp
    · have := hgood j hs
      rw [coeff_X_pow_mul']
      split_ifs
      · exact not_not.mp (Nat.find_min hp (by change _ < a; omega))
      · simp
  have hn : B.det ≠ 0 := by
    rw [det_of_isLowerTriangular B hl]
    apply prod_ne_zero_iff.mpr
    intro j _
    rw [entry]
    simp only [A, of_apply]
    by_cases hj : j ∈ s
    · simp [hj]
    have := hgood j hj
    rw [if_neg hj, coeff_X_pow_mul', if_pos (by omega), show j.val-(j.val-a) = a by omega]
    exact ha
  have hc : A.det.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    change evalRingHom (0:ℤ) A.det ≠ 0
    rw [RingHom.map_det]
    exact hn
  refine ⟨A,s,?_,?_,?_,?_⟩
  · simp [s, Finset.card_compl, card_image_of_injective _ hf]
  · intro h
    exact hc (by rw [h,coeff_zero])
  · by_contra! h
    exact hc (coeff_eq_zero_of_lt_natTrailingDegree (Nat.pos_of_ne_zero h))
  · intro j hj
    refine ⟨j.val-a,(hgood _ hj).2,fun i => ?_⟩
    simp [A,hj]

end A066023.OutputDegree
