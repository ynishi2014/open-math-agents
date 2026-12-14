import A066023OutputPigeonhole

/-! Anisotropic coefficient boxes. The second group of columns costs a
factor H each, so the corresponding input coordinates have shorter sides. -/

open Finset
namespace A066023.OutputDegree

theorem rectangle {q a Q D : ℕ} (h : D ≤ Q) :
    ∃ s : Finset (Box (q+a) Q), s.card = (Q+1)^q * (D+1)^a ∧
      ∀ x ∈ s, ∀ j : Fin a, (x (Fin.natAdd q j)).val ≤ D := by
  let f (p : Box q Q × Box a D) :=
    Fin.append p.1 (fun j => Fin.castLE (Nat.succ_le_succ h) (p.2 j))
  have hf : Function.Injective f := by
    intro p r he
    apply Prod.ext
    · funext j
      simpa only [f, Fin.append_left] using congrFun he (Fin.castAdd a j)
    · funext j
      apply Fin.castLE_injective (Nat.succ_le_succ h)
      simpa only [f, Fin.append_right] using congrFun he (Fin.natAdd q j)
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ hf]
    simp [Box]
  · intro x hx j
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    simp only [f, Fin.append_right, Fin.val_castLE]
    exact Nat.le_of_lt_succ (p.2 j).isLt

theorem rectangular_kernel {q a Q D E H M r : ℕ} (hD : D ≤ Q) (hQ : H*D = Q)
    (A : Matrix (Fin M) (Fin (q+a)) ℤ)
    (h₁ : ∀ i (j : Fin q), (A i (Fin.castAdd a j)).natAbs ≤ E)
    (h₂ : ∀ i (j : Fin a), (A i (Fin.natAdd q j)).natAbs ≤ E*H)
    (hcount : (2*((q+a)*E*Q)+1)^M * (Q+1)^r < (Q+1)^q * (D+1)^a) :
    ∃ v : Fin (r+1) → Fin (q+a) → ℤ, LinearIndependent ℚ (fun i => rational (v i)) ∧
      ∀ i, A.mulVec (v i) = 0 ∧ (∀ j, (v i j).natAbs ≤ Q) ∧
        ∀ j : Fin a, (v i (Fin.natAdd q j)).natAbs ≤ D := by
  obtain ⟨s,hs,hs'⟩ := rectangle (q := q) (a := a) hD
  let B := (q+a)*E*Q
  have row (x : Box (q+a) Q) (hx : x ∈ s) (i : Fin M) :
      (A.mulVec (integral x) i).natAbs ≤ B := by
    unfold Matrix.mulVec dotProduct
    apply (Int.natAbs_sum_le _ _).trans
    have he := sum_le_card_nsmul (univ : Finset (Fin (q+a)))
      (fun j => (A i j * integral x j).natAbs) (E*Q) (by
        intro j _
        rw [Int.natAbs_mul]
        cases j using Fin.addCases with
        | left j =>
          apply Nat.mul_le_mul (h₁ i j)
          simpa [integral] using Nat.le_of_lt_succ (x (Fin.castAdd a j)).isLt
        | right j =>
          have hm := Nat.mul_le_mul (h₂ i j)
            (show (integral x (Fin.natAdd q j)).natAbs ≤ D by simpa [integral] using hs' x hx j)
          rwa [Nat.mul_assoc, hQ] at hm)
    simpa [B, smul_eq_mul, mul_assoc] using he
  let f (x : Box (q+a) Q) (i : Fin M) : Fin (2*B+1) :=
    ⟨min (A.mulVec (integral x) i + B).toNat (2*B), by omega⟩
  have hf (x : Box (q+a) Q) (hx : x ∈ s) (i : Fin M) :
      ((f x i).val:ℤ) = A.mulVec (integral x) i + B := by
    have := row x hx i
    simp only [f]
    omega
  obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := s) (t := univ) (f := f) (n := (Q+1)^r) (fun _ _ => mem_univ _)
    (by simpa [B, Fintype.card_fun, hs] using hcount)
  obtain ⟨v,hv,hw⟩ := independent_differences _ hy
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨x,hx,z,hz,hi⟩ := hw i
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  obtain ⟨hz',hz''⟩ := mem_filter.mp hz
  rw [hi, Matrix.mulVec_sub, sub_eq_zero]
  refine ⟨?_,?_,?_⟩
  · funext j
    apply add_right_cancel (b := (B:ℤ))
    rw [← hf x hx', ← hf z hz', hx'', hz'']
  · intro j
    simp only [Pi.sub_apply, integral]
    have := (x j).isLt
    have := (z j).isLt
    omega
  · intro j
    simp only [Pi.sub_apply, integral]
    have := hs' x hx' j
    have := hs' z hz' j
    omega

theorem scaled_count {d E H : ℕ} (hd : 0 < d) (he : 0 < E) (hh : 0 < H) :
    let q := 8*d+4
    let a := 10*d+2
    let M := 14*d+3
    let K := (3*(q+a)*E)^9
    let Q := K*H^6
    let D := K*H^5
    (2*((q+a)*E*Q)+1)^M * (Q+1)^(2*d+3) < (Q+1)^q * (D+1)^a := by
  intro q a M K Q D
  let C := 3*(q+a)*E
  have hc : 1 < C := by
    have hq : 0 < q+a := by unfold q a; omega
    unfold C
    nlinarith
  have hk : 0 < K := by unfold K q a; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have h : 2*((q+a)*E*Q)+1 ≤ C*Q := by
    have : 0 < (q+a)*E*Q := by unfold q a; positivity
    unfold C
    nlinarith
  let p := 6*d+1
  have hn : M+9*M < 9*p+9*a := by unfold M p a; omega
  have hm : 6*M ≤ 6*p+5*a := by unfold M p a; omega
  have hmain : (C*Q)^M < Q^p * D^a := by
    calc
      _ = C^(M+9*M)*H^(6*M) := by
        change (C*(C^9*H^6))^M = _
        rw [mul_pow C _ M, mul_pow (C^9) (H^6), ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      _ < C^(9*p+9*a)*H^(6*p+5*a) := by
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hc hn)
          (by positivity)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh hm))
      _ = _ := by
        change _ = (C^9*H^6)^p * (C^9*H^5)^a
        rw [mul_pow (C^9) (H^6), mul_pow (C^9) (H^5), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, pow_add C, pow_add H]
        ac_rfl
  have hs : (2*((q+a)*E*Q)+1)^M < (Q+1)^p * (D+1)^a :=
    lt_of_le_of_lt (Nat.pow_le_pow_left h M) (hmain.trans_le (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.pow_le_pow_left (Nat.le_succ _) _)))
  apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hs (by positivity))
  rw [mul_right_comm, ← pow_add, show p + (2*d+3) = q by unfold p q; omega]

theorem scaled_solutions {d E H : ℕ} (hd : 0 < d) (he : 0 < E) (hh : 0 < H)
    (A : Matrix (Fin (14*d+3)) (Fin ((8*d+4)+(10*d+2))) ℤ)
    (h₁ : ∀ i (j : Fin (8*d+4)), (A i (Fin.castAdd (10*d+2) j)).natAbs ≤ E)
    (h₂ : ∀ i (j : Fin (10*d+2)), (A i (Fin.natAdd (8*d+4) j)).natAbs ≤ E*H) :
    let K := (3*((8*d+4)+(10*d+2))*E)^9
    ∃ v : Fin (2*d+4) → Fin ((8*d+4)+(10*d+2)) → ℤ,
      LinearIndependent ℚ (fun i => rational (v i)) ∧
      ∀ i, A.mulVec (v i) = 0 ∧ (∀ j, (v i j).natAbs ≤ K*H^6) ∧
        ∀ j : Fin (10*d+2), (v i (Fin.natAdd (8*d+4) j)).natAbs ≤ K*H^5 := by
  intro K
  apply rectangular_kernel (r := 2*d+3) (H := H) (E := E)
    (Q := K*H^6) (D := K*H^5) _ _ A h₁ h₂ (scaled_count hd he hh)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide))
  · ring

end A066023.OutputDegree
