import Mathlib

/-! Six small integral solutions for the two-layer construction, for any
integer matrix with the specified entry bound and numbers of rows and columns. -/

open Finset
namespace A066023.OutputDegree

abbrev Box (N K : ℕ) := Fin N → Fin (K+1)

def integral {N K : ℕ} (x : Box N K) (j : Fin N) : ℤ := (x j).val

def rational {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : ℚ := v j

theorem independent_differences {N K r : ℕ} (s : Finset (Box N K))
    (hs : (K+1)^r < s.card) :
    ∃ v : Fin (r+1) → Fin N → ℤ, LinearIndependent ℚ (fun i => rational (v i)) ∧
      ∀ i, ∃ x ∈ s, ∃ y ∈ s, v i = integral x - integral y := by
  induction r generalizing s with
  | zero =>
    rw [pow_zero] at hs
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
    refine ⟨fun _ => integral x - integral y, ?_, fun _ => ⟨x,hx,y,hy,rfl⟩⟩
    change LinearIndependent ℚ (fun _ : Fin 1 => rational (integral x - integral y))
    rw [linearIndependent_unique_iff]
    intro h
    apply hxy
    ext j
    have hj := congrFun h j
    simpa [rational, integral, sub_eq_zero] using hj
  | succ r ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp
      (lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) hs)
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.mp hxy
    obtain ⟨a,_,ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := s) (t := univ) (f := fun z => z j) (n := (K+1)^r)
      (fun _ _ => mem_univ _) (by simpa [pow_succ', Fintype.card_fin] using hs)
    obtain ⟨v,hv,hw⟩ := ih _ ha
    let p : (Fin N → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj j
    have he : Submodule.span ℚ (Set.range fun i => rational (v i)) ≤ LinearMap.ker p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨z,hz,w,hw',hi⟩ := hw i
      change rational (v i) ∈ LinearMap.ker p
      rw [LinearMap.mem_ker, hi]
      simp [p, rational, integral, (mem_filter.mp hz).2, (mem_filter.mp hw').2]
    have hn : rational (integral x - integral y) ∉
        Submodule.span ℚ (Set.range fun i => rational (v i)) := by
      intro h
      have := LinearMap.mem_ker.mp (he h)
      exact hj (by apply Fin.ext; simpa [p, rational, integral, sub_eq_zero] using this)
    refine ⟨Fin.cons (integral x - integral y) v, ?_, ?_⟩
    · have eq : (fun i => rational (Fin.cons (α := fun _ => Fin N → ℤ) (integral x - integral y) v i)) =
          Fin.cons (rational (integral x - integral y)) (fun i => rational (v i)) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [eq]
      exact hv.finCons hn
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨x,hx,y,hy,by simp⟩
      | succ i =>
        obtain ⟨z,hz,w,hw',hi⟩ := hw i
        exact ⟨z,(mem_filter.mp hz).1,w,(mem_filter.mp hw').1,by simpa using hi⟩

theorem small_kernel {N M E K r : ℕ} (A : Matrix (Fin M) (Fin N) ℤ)
    (hb : ∀ i j, (A i j).natAbs ≤ E)
    (hc : (2*(N*E*K)+1)^M * (K+1)^r < (K+1)^N) :
    ∃ v : Fin (r+1) → Fin N → ℤ, LinearIndependent ℚ (fun i => rational (v i)) ∧
      ∀ i, A.mulVec (v i) = 0 ∧ ∀ j, (v i j).natAbs ≤ K := by
  let B := N*E*K
  have row (x : Box N K) (i : Fin M) : (A.mulVec (integral x) i).natAbs ≤ B := by
    unfold Matrix.mulVec dotProduct
    apply (Int.natAbs_sum_le _ _).trans
    have he := sum_le_card_nsmul (univ : Finset (Fin N))
      (fun j => (A i j * integral x j).natAbs) (E*K) (by
        intro j _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hb i j) (by simpa [integral] using Nat.le_of_lt_succ (x j).isLt))
    simpa [B, smul_eq_mul, mul_assoc] using he
  let f (x : Box N K) (i : Fin M) : Fin (2*B+1) :=
    ⟨(A.mulVec (integral x) i + B).toNat, by have := row x i; omega⟩
  have hf (x : Box N K) (i : Fin M) : (f x i).val = (A.mulVec (integral x) i + B).toNat := rfl
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := (K+1)^r)
    (by simpa [Box, Fintype.card_fun, B] using hc)
  obtain ⟨v,hv,hw⟩ := independent_differences _ ha
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨x,hx,y,hy,hi⟩ := hw i
  rw [hi, Matrix.mulVec_sub, sub_eq_zero]
  constructor
  · funext j
    have he := congrArg (fun z => (z j).val) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    change (f x j).val = (f y j).val at he
    rw [hf, hf] at he
    have := row x j
    have := row y j
    omega
  · intro j
    simp only [Pi.sub_apply, integral]
    have := (x j).isLt
    have := (y j).isLt
    omega

theorem box_count {b E N M r : ℕ} (he : 0 < E) (hm : M < 9*b) (hc : b+(M+r) = N) :
    let K := (3*N*E)^9
    (2*(N*E*K)+1)^M * (K+1)^r < (K+1)^N := by
  intro K
  have hn : 0 < N := by omega
  have hp : 1 < 3*N*E := by
    nlinarith
  have hk : 0 < K := by unfold K; positivity
  have h : 2*(N*E*K)+1 ≤ 3*N*E*(K+1) := by
    have hne : 0 < N*E := by positivity
    nlinarith [Nat.zero_le (N*E*K)]
  calc
    _ ≤ (3*N*E*(K+1))^M * (K+1)^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = (3*N*E)^M * (K+1)^(M+r) := by rw [mul_pow, pow_add (K+1) M r, mul_assoc]
    _ < (K+1)^b * (K+1)^(M+r) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      apply lt_of_lt_of_le (Nat.pow_lt_pow_right hp hm)
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_succ _) _
    _ = _ := by rw [← pow_add, hc]

theorem six_solutions {b E : ℕ} (hb : 2 ≤ b) (he : 0 < E)
    (A : Matrix (Fin (7*b+3)) (Fin (8*b+8)) ℤ) (ha : ∀ i j, (A i j).natAbs ≤ E) :
    ∃ v : Fin 6 → Fin (8*b+8) → ℤ, LinearIndependent ℚ (fun i => rational (v i)) ∧
      ∀ i, A.mulVec (v i) = 0 ∧ ∀ j, (v i j).natAbs ≤ (3*(8*b+8)*E)^9 :=
  small_kernel (r := 5) A ha (box_count (b := b) he (by omega) (by omega))

/-- With b = 2d the same coefficient bound gives b+4 independent solutions. -/
theorem many_solutions {d E : ℕ} (hd : 0 < d) (he : 0 < E)
    (A : Matrix (Fin (14*d+3)) (Fin (18*d+6)) ℤ) (ha : ∀ i j, (A i j).natAbs ≤ E) :
    ∃ v : Fin (2*d+4) → Fin (18*d+6) → ℤ, LinearIndependent ℚ (fun i => rational (v i)) ∧
      ∀ i, A.mulVec (v i) = 0 ∧ ∀ j, (v i j).natAbs ≤ (3*(18*d+6)*E)^9 :=
  small_kernel (r := 2*d+3) A ha (box_count (b := 2*d) he (by omega) (by omega))

end A066023.OutputDegree
