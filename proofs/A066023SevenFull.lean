import A066023SevenOrbit

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "J" => Option (Fin 6)
variable {g h : ℚ[X]} {u : L}
variable {D : SevenGrid g h u} (B : SevenCluster D)

private theorem seven_zero_row {S : Type*} [CommRing S] [Nontrivial S] {P : S[X]} (small : P.natDegree < 21)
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

local notation "S" => CurveModSeven

theorem SevenCluster.product_le (μ : CurveO) :
    (B.product+C μ).natDegree ≤ 7 := by
  rw [natDegree_add_C]
  unfold SevenCluster.product
  apply (natDegree_prod_le ..).trans
  have b (j) : (B.factor j).natDegree ≤ 1 := by
    unfold SevenCluster.factor
    split <;> compute_degree
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => b j)

theorem SevenCluster.derivative_ne (μ : CurveO) :
    derivative ((B.product+C μ).map curveRed) ≠ 0 := by
  obtain ⟨Q,e,unit⟩ := B.product_split B.main_mem
  let t := B.point B.main_mem 0
  intro z
  have ev := congrArg (eval (curveRed t)) z
  rw [e,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,derivative_add,derivative_C,add_zero,
    derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_add,
    eval_mul,eval_sub,eval_X,eval_C,show t = B.point B.main_mem 0 from rfl,sub_self,zero_mul,add_zero,
    eval_zero,eval_map,eval₂_at_apply] at ev
  exact ((unit 0).map curveRed).ne_zero ev

theorem SevenCluster.useful_row (μ : CurveO) {v : ℕ} (low : v ≤ 2) :
    let P := ((B.product+C μ)^v).map curveMod
    ∃ j : ℕ, j < 7 ∧ P.natDegree < j+14 ∧
      (IsUnit (P.coeff j) ∨ IsUnit (P.coeff (j+7))) := by
  intro P
  by_cases zero : v = 0
  · exact ⟨0,by decide,by simp [P,zero],Or.inl (by simp [P,zero])⟩
  let U := B.product+C μ
  have d : (U^v).natDegree ≤ 14 := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul low (B.product_le _)
  have dp : P.natDegree ≤ 14 := natDegree_map_le.trans d
  have du := B.derivative_ne μ
  have nz : U.map curveRed ≠ 0 := fun e => du (by rw [show B.product+C μ = U from rfl,e,
    derivative_zero])
  have ne : derivative ((U^v).map curveRed) ≠ 0 := by
    rw [Polynomial.map_pow,derivative_pow]
    have nv : (v:CurveResidue) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff CurveResidue 7]
      omega
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr nv) (pow_ne_zero _ nz)) du
  obtain ⟨k,hk⟩ : ∃ k, (derivative ((U^v).map curveRed)).coeff k ≠ 0 := by
    by_contra! no
    exact ne (by ext i; rw [no,coeff_zero])
  rw [coeff_derivative,←Nat.cast_succ] at hk
  have kn := left_ne_zero_of_mul hk
  have km := right_ne_zero_of_mul hk
  rw [Ne,CharP.cast_eq_zero_iff CurveResidue 7] at km
  have le := (le_natDegree_of_ne_zero kn).trans (natDegree_map_le.trans d)
  have unit : IsUnit (P.coeff (k+1)) := by
    rw [coeff_map] at kn
    unfold P
    rw [coeff_map]
    apply IsUnit.map
    exact IsLocalRing.notMem_maximalIdeal.mp (by rw [←IsLocalRing.residue_eq_zero_iff]; exact kn)
  by_cases lt : k+1 < 7
  · exact ⟨k+1,lt,by omega,Or.inl unit⟩
  · exact ⟨k+1-7,by omega,by omega,Or.inr (by rw [Nat.sub_add_cancel (by omega : 7 ≤ k+1)]; exact unit)⟩

theorem SevenCluster.full_impossible (pu : IsPrimitiveRoot u 7) (μ : CurveO)
    {v : ℕ} (low : v ≤ 2) {V : CurveO[X]} (dv : V.natDegree ≤ 20)
    {z : Fin 6 → F} (orbit : curveOrbit z)
    (fine : ∀ i, X^7-C (algebraMap F S (z i)) ∣ V.map curveMod -
      C (curveMod (curveKappa pu i))*((B.product+C μ).map curveMod)^v) : False := by
  let P := ((B.product+C μ)^v).map curveMod
  let W := V.map curveMod
  have dw : W.natDegree < 21 := natDegree_map_le.trans_lt (by omega : V.natDegree < 21)
  obtain ⟨j,hj,dp,good⟩ := B.useful_row μ low
  change P.natDegree < j+14 at dp
  apply seven_row_obstruction pu orbit (W.coeff j) (W.coeff (j+7)) (W.coeff (j+14))
    (P.coeff j) (P.coeff (j+7)) good
  intro i
  let k := curveMod (curveKappa pu i)
  have d : X^7-C (algebraMap F S (z i)) ∣ W-C k*P := by
    unfold P; rw [Polynomial.map_pow]; exact fine i
  have e := seven_zero_row ((natDegree_sub_le W (C k*P)).trans_lt
    (max_lt dw ((natDegree_C_mul_le ..).trans_lt (by omega : P.natDegree < 21)))) d j hj
  simp only [coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt dp] at e
  dsimp only
  unfold k at e
  linear_combination e

end
end A066023.Parametric
