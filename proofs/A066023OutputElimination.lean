import A066023OutputDegree

/-! Elimination with no bound on the input degree. The only input
coefficients used in bounding [X^k] are those through order k. -/

noncomputable section
open Polynomial
namespace A066023.OutputDegree

def Window (P : ℤ[X]) (k B : ℕ) : Prop := ∀ i ≤ k, (P.coeff i).natAbs ≤ B

theorem Window.mul {P Q : ℤ[X]} {k A B : ℕ} (hp : Window P k A) (hq : Window Q k B) :
    Window (P * Q) k ((k+1) * A * B) := by
  intro i hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.range i.succ)
    (fun j => (P.coeff j * Q.coeff (i-j)).natAbs) (A*B) (by
      intro j hj
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hp j (by have := Finset.mem_range.mp hj; omega)) (hq _ (by omega)))
  rw [Finset.card_range, smul_eq_mul] at h
  rw [Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi))

theorem Window.prod {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (b : ι → ℕ) (k : ℕ)
    (h : ∀ i, Window (f i) k (b i)) :
    Window (∏ i ∈ s, f i) k ((k+1)^s.card * ∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    simp [coeff_one]
    split <;> simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hm := (h a).mul ih
    convert hm using 1
    ring

theorem window_det {m k : ℕ} (M : Matrix (Fin m) (Fin m) ℤ[X]) (b : Fin m → ℕ)
    (h : ∀ i j, Window (M i j) k (b j)) :
    Window M.det k (m.factorial * ((k+1)^m * ∏ j, b j)) := by
  intro l hl
  rw [Matrix.det_apply, finsetSum_coeff]
  apply (Int.natAbs_sum_le _ _).trans
  have hb (σ : Equiv.Perm (Fin m)) :
      ((Equiv.Perm.sign σ • ∏ i, M (σ i) i).coeff l).natAbs ≤ (k+1)^m * ∏ i, b i := by
    rw [Units.smul_def, coeff_smul, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul]
    simpa using Window.prod Finset.univ (fun i => M (σ i) i) b k (fun i => h _ _) l hl
  simpa [Fintype.card_perm, smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun σ _ => hb σ)

theorem resultant_coeff_bound (G R : Bi) (d r k : ℕ) :
    ((G.resultant R d r).coeff k).natAbs ≤
      (d+r).factorial * ((k+1)^(d+r) * (height R ^ d * height G ^ r)) := by
  let b : Fin (d+r) → ℕ := Fin.addCases (fun _ => height R) (fun _ => height G)
  have h (i j : Fin (d+r)) : Window (sylvester G R d r i j) k (b j) := by
    intro l _
    induction j using Fin.addCases
    · simp only [b, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact coeff_le_height R _ _
      · simp
    · simp only [b, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact coeff_le_height G _ _
      · simp
  have he : (∏ j, b j) = height R ^ d * height G ^ r := by
    rw [Fin.prod_univ_add]
    simp [b]
  rw [← he]
  exact window_det _ b h k le_rfl

theorem resultant_vanish {G R : Bi} {n : ℕ} {t : ℤ} (hd : 0 < G.natDegree)
    (hg : value G n t = 0) (hr : value R n t = 0) :
    (G.resultant R).eval (n : ℤ) = 0 := by
  obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant G R le_rfl le_rfl
    (Or.inl hd.ne')
  have hv := congrArg (fun S : Bi => value S n t) he
  unfold value at *
  simpa only [eval₂_add, eval₂_mul, hg, hr, zero_mul, zero_add, eval₂_C,
    coe_evalRingHom, eq_comm] using hv

theorem elimination_bound {G R : Bi} {n : ℕ} {t : ℤ} (hn : 0 < n) (hd : 0 < G.natDegree)
    (hg : value G n t = 0) (hr : value R n t = 0) (he : G.resultant R ≠ 0) :
    n ≤ (G.natDegree+R.natDegree).factorial *
      (((G.resultant R).natTrailingDegree+1)^(G.natDegree+R.natDegree) *
        (height R ^ G.natDegree * height G ^ R.natDegree)) :=
  (root_le_low hn he (resultant_vanish hd hg hr)).trans (resultant_coeff_bound G R _ _ _)

end A066023.OutputDegree
