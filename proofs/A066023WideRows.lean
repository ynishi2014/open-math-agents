import A066023WideMoments

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7




local notation "S" => CurveModSeven
variable {u : L}

private theorem wide_rows_zero {R : Type*} [CommRing R] [Nontrivial R] {P : R[X]}
    (small : P.natDegree < 35) {z : R} (div : X^7-C z ∣ P) (j : ℕ) (hj : j < 7) :
    ∑ k : Fin 5, z^k.val * P.coeff (j+7*k.val) = 0 := by
  obtain ⟨q,rfl⟩ := div
  by_cases eq : q = 0
  · simp [eq]
  rw [(monic_X_pow_sub_C z (by decide : 7 ≠ 0)).natDegree_mul' eq,
    natDegree_X_pow_sub_C] at small
  rw [sub_mul]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Fin.val_zero,Fin.val_succ,coeff_sub,coeff_C_mul]
  norm_num only [Nat.add_zero,Nat.mul_zero,Nat.mul_one,Nat.reduceAdd,Nat.reduceMul]
  rw [show j+28 = j+21+7 by omega,coeff_X_pow_mul q 7 (j+21),
    show j+21 = j+14+7 by omega,coeff_X_pow_mul q 7 (j+14),
    coeff_X_pow_mul q 7 j,show j+14 = j+7+7 by omega,coeff_X_pow_mul q 7 (j+7),
    coeff_X_pow_mul',if_neg hj.not_ge,
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j+7+7+7+7)]
  ring

theorem wide_five_relation {P V : S[X]} (dp : P.natDegree < 35) (dv : V.natDegree < 35)
    {z a : S} (div : X^7-C z ∣ V-C a*P) (j : ℕ) (hj : j < 7) :
    ∑ k : Fin 5, z^k.val*V.coeff (j+7*k.val) =
      ∑ k : Fin 5, z^k.val*(a*P.coeff (j+7*k.val)) := by
  have d := (natDegree_sub_le V (C a*P)).trans_lt
    (max_lt dv ((natDegree_C_mul_le ..).trans_lt dp))
  have e := wide_rows_zero d div j hj
  simp only [coeff_sub,coeff_C_mul,mul_sub,Finset.sum_sub_distrib] at e
  exact sub_eq_zero.mp e


theorem wide_fourier_row (pu : IsPrimitiveRoot u 7) (b : ℕ) (top : Bool)
    {P V : S[X]} (dp : P.natDegree < 35) (dv : V.natDegree < 35)
    (div : ∀ i ∈ wideIndices b, X^7-C (algebraMap F S (higherCharacter top i)) ∣
      V-C (curveMod (curveKappa pu i))*P) (j : ℕ) (hj : j < 7) (x : ℕ) :
    ∑ k : Fin 5, algebraMap F S (widePower b top (x+k.val))*V.coeff (j+7*k.val) =
      ∑ k : Fin 5, wideFourier pu b top (x+k.val)*P.coeff (j+7*k.val) := by
  let s (i) := higherCharacter top i
  let f := algebraMap F S
  have e (i) (hi : i ∈ wideIndices b) :
      ∑ k : Fin 5, f (s i ^ (x+k.val)) * V.coeff (j+7*k.val) =
      ∑ k : Fin 5, f (s i ^ (x+k.val)) * curveMod (curveKappa pu i) *
        P.coeff (j+7*k.val) := by
    have eq := congrArg (fun t => f (s i^x)*t) (wide_five_relation dp dv (div i hi) j hj)
    simp only [Finset.mul_sum] at eq
    refine Eq.trans (Finset.sum_congr rfl ?_) (eq.trans (Finset.sum_congr rfl ?_))
    all_goals
      intro k _
      unfold f s
      rw [pow_add,map_mul,map_pow _ _ k.val]
      ring
  have sum := Finset.sum_congr (s₁ := wideIndices b) rfl (fun i hi => e i hi)
  rw [Finset.sum_comm,Finset.sum_comm (s := wideIndices b)] at sum
  simp only [←Finset.sum_mul,←map_sum] at sum
  exact sum


end
end A066023.Parametric
