import A066023CurveKappaRank

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

local notation "F" => ZMod 7
local notation "R" => CurveModSeven

section
variable {S : Type*} [CommRing S] [Nontrivial S]

private theorem zero_row {P : S[X]} (small : P.natDegree < 21)
    {z : S} (div : X^7-C z ∣ P) (j : ℕ) (hj : j < 7) :
    P.coeff j + z*P.coeff (j+7) + z^2*P.coeff (j+14) = 0 := by
  obtain ⟨q,rfl⟩ := div
  by_cases eq : q = 0
  · simp [eq]
  rw [(monic_X_pow_sub_C z (by decide : 7 ≠ 0)).natDegree_mul' eq,
    natDegree_X_pow_sub_C] at small
  rw [sub_mul,coeff_sub,coeff_sub,coeff_sub,show j+14 = j+7+7 by omega,
    coeff_X_pow_mul q 7 (j+7),coeff_X_pow_mul q 7 j,coeff_X_pow_mul',if_neg hj.not_ge,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (by omega : q.natDegree < j+7+7)]
  ring

/-- Coefficient comparison in the quotient by X^7-z, including rings with
zero divisors. -/
theorem curve_row {P V : S[X]} (dp : P.natDegree < 14) (dv : V.natDegree < 21)
    {z k : S} (div : X^7-C z ∣ V-C k*P) (j : ℕ) (hj : j < 7) :
    V.coeff j + z*V.coeff (j+7) + z^2*V.coeff (j+14) =
      k*(P.coeff j + z*P.coeff (j+7)) := by
  have small := (natDegree_sub_le V (C k*P)).trans_lt
    (max_lt dv ((natDegree_C_mul_le ..).trans_lt (dp.trans (by decide))))
  have e := zero_row small div j hj
  simp only [coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    (show P.natDegree < j+14 by omega)] at e
  linear_combination e

theorem curve_top_row {P V : S[X]} (dp : P.natDegree < 7) (dv : V.natDegree < 21)
    {z k : S} (div : X^7-C z ∣ V-C k*P) :
    V.coeff P.natDegree + z*V.coeff (P.natDegree+7) + z^2*V.coeff (P.natDegree+14) =
      k * P.leadingCoeff := by
  have e := curve_row (dp.trans (by decide)) dv div _ dp
  rwa [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree+7),
    mul_zero,add_zero,coeff_natDegree] at e

/-- Two distinct labels already require a full extra block of seven
degrees in the reduced output. -/
theorem curve_pair_bound {T : Type*} [CommRing T] [IsDomain T] {P V : T[X]} (ne : P ≠ 0)
    (dp : P.natDegree < 7) {z w k l : T} (diff : k ≠ l)
    (first : X^7-C z ∣ V-C k*P) (second : X^7-C w ∣ V-C l*P) :
    P.natDegree+7 ≤ V.natDegree := by
  by_contra! small
  have dv : V.natDegree < 21 := by omega
  have f := curve_top_row dp dv first
  have g := curve_top_row dp dv second
  have high := coeff_eq_zero_of_natDegree_lt (show V.natDegree < P.natDegree+14 by omega)
  simp only [coeff_eq_zero_of_natDegree_lt small,high,mul_zero,add_zero] at f g
  exact diff (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr ne) (f.symm.trans g))

end

private theorem row_in_span {n : ℕ} (a : Fin n → R) (i : Fin n) (z : F) :
    algebraMap F R z * a i ∈ Submodule.span F (Set.range a) := by
  rw [←Algebra.smul_def]
  exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_range_self i))

theorem curve_rank_three {u : L} (pu : IsPrimitiveRoot u 7)
    {P V : R[X]} (dp : P.natDegree < 7) (unit : IsUnit P.leadingCoeff)
    (dv : V.natDegree < 21) (S : Finset (Fin 6)) (z : Fin 6 → F)
    (div : ∀ i ∈ S, X^7-C (algebraMap F R (z i)) ∣ V-C (curveMod (curveKappa pu i))*P) :
    S.card ≤ 3 := by
  let a (k : Fin 3) := V.coeff (P.natDegree + k.val*7)
  apply curve_kappa_rank pu S a _ unit
  intro i hi
  rw [←curve_top_row dp dv (div i hi)]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.subset_span (Set.mem_range_self (f := a) 0)
    · exact row_in_span a 1 (z i)
  · rw [←map_pow]
    exact row_in_span a 2 (z i ^ 2)

theorem curve_rank_two {u : L} (pu : IsPrimitiveRoot u 7)
    {P V : R[X]} (dp : P.natDegree < 7) (unit : IsUnit P.leadingCoeff)
    (dv : V.natDegree < 14) (S : Finset (Fin 6)) (z : Fin 6 → F)
    (div : ∀ i ∈ S, X^7-C (algebraMap F R (z i)) ∣ V-C (curveMod (curveKappa pu i))*P) :
    S.card ≤ 2 := by
  let a (k : Fin 2) := V.coeff (P.natDegree + k.val*7)
  apply curve_kappa_rank pu S a _ unit
  intro i hi
  rw [←curve_top_row dp (dv.trans (by decide)) (div i hi),coeff_eq_zero_of_natDegree_lt
    (by omega : V.natDegree < P.natDegree + 14),mul_zero,add_zero]
  apply Submodule.add_mem
  · exact Submodule.subset_span (Set.mem_range_self (f := a) 0)
  · exact row_in_span a 1 (z i)

end
end A066023.Parametric
