import A066023OutputKernel

/-! A kernel vector is already determined by its first polynomial. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {d : ℕ} {P : Bi} {V : Fin (numQ d) → Bi} {v : Vars d} {S : Finset ℕ}
variable {ι : Type} [Fintype ι]

theorem decode_zero (hi : LinearIndependent ℤ V) (hp : P ≠ 0) (hd : P.natDegree = d)
    (hv : (layerMatrix P V).mulVec v = 0) (hz : (decode V v).1 = 0) : v = 0 := by
  obtain ⟨h₀,h₁⟩ := decode_match hd hv
  rw [hz,slice_zero,rhs₀] at h₀
  have ha := (mul_eq_zero.mp h₀.symm).resolve_left (slice_top hp)
  rw [hz,slice_zero,rhs₁,ha,mul_zero,zero_add] at h₁
  have hb := (mul_eq_zero.mp h₁.symm).resolve_left (slice_top hp)
  apply decode_injective hi
  rw [map_zero]
  exact Prod.ext hz (Prod.ext ha hb)

theorem integral_independent {N : ℕ} {x : ι → Fin N → ℤ}
    (h : LinearIndependent ℚ (fun i => rational (x i))) : LinearIndependent ℤ x := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he : ∑ j, (c j : ℚ) • rational (x j) = 0 := by
    funext k
    have ht := congrFun hc k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ht ⊢
    unfold rational
    exact_mod_cast ht
  exact_mod_cast (Fintype.linearIndependent_iff.mp h (fun j => (c j:ℚ)) he i)

theorem decode_independent (hi : LinearIndependent ℤ V) (hp : P ≠ 0) (hd : P.natDegree = d)
    {x : ι → Vars d} (hv : ∀ i, (layerMatrix P V).mulVec (x i) = 0)
    (hx : LinearIndependent ℚ (fun i => rational (x i))) :
    LinearIndependent ℤ (fun i => (decode V (x i)).1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp (integral_independent hx) c
  apply decode_zero hi hp hd
  · rw [Matrix.mulVec_sum]
    apply sum_eq_zero
    intro i _
    rw [Matrix.mulVec_smul,hv,smul_zero]
  · simpa only [map_sum,map_smul,Prod.fst_sum,Prod.smul_fst] using hc

theorem solutions_aux {q a m E H : ℕ} (hd : 0 < d) (he : 0 < E) (hh : 0 < H)
    (hq : q = 8*d+4) (ha : a = 10*d+2) (hm : m = 14*d+3)
    (A : Matrix (Fin m) (Fin (q+a)) ℤ)
    (h₁ : ∀ i (j : Fin q), (A i (Fin.castAdd a j)).natAbs ≤ E)
    (h₂ : ∀ i (j : Fin a), (A i (Fin.natAdd q j)).natAbs ≤ E*H) :
    let K := (3*(q+a)*E)^9
    ∃ x : Fin (2*d+4) → Fin (q+a) → ℤ,
      LinearIndependent ℚ (fun i => rational (x i)) ∧
      ∀ i, A.mulVec (x i) = 0 ∧ (∀ j, (x i j).natAbs ≤ K*H^6) ∧
        ∀ j : Fin a, (x i (Fin.natAdd q j)).natAbs ≤ K*H^5 := by
  subst q a m
  exact scaled_solutions hd he hh A h₁ h₂

def boxBase (d : ℕ) := (3*numVars d*columnBound d)^9

theorem layer_solutions (hd : 0 < d) (he : P.natDegree = d)
    (hV : CycleFamily S (2*d) V) :
    ∃ x : Fin (2*d+4) → Vars d,
      LinearIndependent ℤ (fun i => (decode V (x i)).1) ∧
      ∀ i, (layerMatrix P V).mulVec (x i) = 0 ∧
        (∀ j, (x i j).natAbs ≤ boxBase d * height P^6) ∧
        ∀ j : Fin (numA d+numA d), (x i (Fin.natAdd (numQ d) j)).natAbs ≤
          boxBase d * height P^5 := by
  have hp : P ≠ 0 := fun e => by simp [e] at he; omega
  have hc : 0 < columnBound d := by unfold columnBound; positivity
  obtain ⟨x,hx,h⟩ := solutions_aux hd hc (height_pos hp)
    (by unfold numQ; omega : numQ d = 8*d+4)
    (by unfold numA; omega : numA d + numA d = 10*d+2)
    (by unfold numRows; omega : numRows d = 14*d+3)
    (layerMatrix P V) (layerMatrix_left P hV) (layerMatrix_right hd P V)
  exact ⟨x,decode_independent hV.1 hp he (fun i => (h i).1) hx,h⟩

end A066023.OutputDegree

