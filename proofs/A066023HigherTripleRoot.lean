import A066023HigherTripleSmall

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


local notation "K" => CurveResidue

theorem higher_two_rows {P V : K[X]} (dp : P.natDegree < 14) (dv : V.natDegree < 14)
    {z s : K} (div : X^7-C z ∣ V-C s*P) {j : ℕ} (hj : j < 7) :
    V.coeff j + z*V.coeff (j+7) = s*(P.coeff j + z*P.coeff (j+7)) := by
  have h := curve_row dp (dv.trans (by decide)) div j hj
  rwa [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < j+14),mul_zero,add_zero] at h

theorem higher_row_factor {P : K[X]} (dp : P.natDegree < 14) (z : F)
    (eq : ∀ j < 7, P.coeff j + algebraMap F K z * P.coeff (j+7) = 0) :
    (X-C (algebraMap F K z))^7 ∣ P := by
  let r := algebraMap F K z
  let T := X^7-C r
  let A := P %ₘ T
  have small : A.natDegree < 7 := by
    have ne : T ≠ 1 := by
      intro h
      have d := congrArg natDegree h
      rw [show T = X^7-C r from rfl,natDegree_X_pow_sub_C,natDegree_one] at d
      omega
    have h := natDegree_modByMonic_lt P (monic_X_pow_sub_C r (by decide : 7 ≠ 0)) ne
    rwa [natDegree_X_pow_sub_C] at h
  have div : T ∣ P-C 1*A := by
    rw [C_1,one_mul]
    exact ⟨P /ₘ T,sub_eq_iff_eq_add'.mpr (modByMonic_add_div P T).symm⟩
  have zero : A = 0 := by
    ext j
    rw [coeff_zero]
    by_cases h : j < 7
    · have e := higher_two_rows (small.trans (by decide)) dp div h
      rw [eq j h,one_mul,coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < j+7),
        mul_zero,add_zero] at e
      exact e.symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [zero,mul_zero,sub_zero] at div
  rw [sub_pow_char,←map_pow,←map_pow,ZMod.pow_card]
  exact div

theorem higher_triple_root {T : Finset (Fin 6)} (size : T.card = 3) {z : Fin 6 → F}
    (inj : Set.InjOn z T) {P V : K[X]} (dp : P.natDegree < 14) (dv : V.natDegree < 14)
    (large : 7 ≤ P.natDegree) (ne : P ≠ 0)
    (div : ∀ i ∈ T, X^7-C (algebraMap F K (z i)) ∣
      V-C (algebraMap F K (diskIndex i))*P) :
    ∃ r : F, (X-C (algebraMap F K r))^7 ∣ P := by
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < T.card)
  let f (a : Fin 6 → F) := (z j-z k)*a i+(z k-z i)*a j+(z i-z j)*a k
  let b := f diskIndex
  let c := f (fun t => diskIndex t*z t)
  have rel (n) (hn : n < 7) :
      algebraMap F K b * P.coeff n + algebraMap F K c * P.coeff (n+7) = 0 := by
    have row (t) (ht : t ∈ T) := higher_two_rows dp dv (div t ht) hn
    unfold b c f
    simp only [map_add,map_sub,map_mul]
    linear_combination -(algebraMap F K (z j)-algebraMap F K (z k))*row i hi -
      (algebraMap F K (z k)-algebraMap F K (z i))*row j hj -
      (algebraMap F K (z i)-algebraMap F K (z j))*row k hk
  by_cases hb : b = 0
  · have nc : c ≠ 0 := by
      intro hc
      have ds : diskIndex i ≠ diskIndex j :=
        fun e => ij ((by decide : ∀ i j, diskIndex i = diskIndex j → i = j) _ _ e)
      apply (mul_ne_zero (sub_ne_zero.mpr (fun e => jk (inj hj hk e)))
        (mul_ne_zero (sub_ne_zero.mpr (fun e => ik (inj hi hk e))) (sub_ne_zero.mpr ds)))
      unfold b f at hb
      unfold c f at hc
      linear_combination hc - z k * hb
    have low : P.natDegree < 7 := by
      by_contra! big
      have e := rel (P.natDegree-7) (by omega)
      rw [hb,map_zero,zero_mul,zero_add,Nat.sub_add_cancel big,coeff_natDegree] at e
      exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F K).injective).mpr nc)
        (leadingCoeff_ne_zero.mpr ne) e
    omega
  · refine ⟨c/b,higher_row_factor dp _ ?_⟩
    intro n hn
    apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap F K).injective).mpr hb)
    rw [mul_zero,mul_add,←mul_assoc,←map_mul,mul_div_cancel₀ _ hb]
    exact rel n hn

end
end A066023.Parametric
