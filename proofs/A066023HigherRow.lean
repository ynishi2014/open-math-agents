import A066023HigherGrowth

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "S" => CurveModSeven
variable {u : L}

private def secondTerm (i : Fin 6) : F := (i.val+1).choose 2

private theorem twice_kappa (pu : IsPrimitiveRoot u 7) (i : Fin 6) :
    let t := curveMod (curveRoot pu)-1
    t^4*curveMod (curveKappa pu i) = algebraMap F S (diskIndex i)*t^4 +
      algebraMap F S (secondTerm i)*t^5 := by
  intro t
  have nil : t^6 = 0 := (curve_nil_index pu 6).mpr le_rfl
  have n7 : t^7 = 0 := by rw [pow_succ t 6,nil,zero_mul]
  have n8 : t^8 = 0 := by rw [pow_succ t 7,n7,zero_mul]
  have n9 : t^9 = 0 := by rw [pow_succ t 8,n8,zero_mul]
  have h : curveMod (curveKappa pu i) = ∑ j ∈ Finset.range (i.val+1), (t+1)^j := by
    simp [curveKappa,t]
  rw [h]
  unfold diskIndex secondTerm
  simp only [map_add,map_one,map_natCast]
  fin_cases i <;> norm_num [Finset.sum_range_succ,Nat.choose] <;> ring_nf <;>
    simp [nil,n7,n8,n9]

theorem higher_triple_obstruction (pu : IsPrimitiveRoot u 7)
    {T : Finset (Fin 6)} (size : 2 < T.card)
    {z : Fin 6 → F} (inj : Set.InjOn z T)
    (a b : S)
    (row : ∀ i ∈ T, a+b*algebraMap F S (z i) =
      (curveMod (curveRoot pu)-1)^4 * curveMod (curveKappa pu i)) : False := by
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp size
  let t := curveMod (curveRoot pu)-1
  let f (l : Fin 6 → F) := (z j-z k)*l i+(z k-z i)*l j+(z i-z j)*l k
  have zero : algebraMap F S (f diskIndex)*t^4 + algebraMap F S (f secondTerm)*t^5 = 0 := by
    have r (l) (hl : l ∈ T) := (row l hl).trans (twice_kappa pu l)
    unfold f t
    have x := r i hi
    have y := r j hj
    have w := r k hk
    simp only [map_add,map_sub,map_mul]
    linear_combination -(algebraMap F S (z j)-algebraMap F S (z k))*x -
      (algebraMap F S (z k)-algebraMap F S (z i))*y -
      (algebraMap F S (z i)-algebraMap F S (z j))*w
  obtain ⟨_,r1,r2⟩ := curve_trace_independent pu 0 (f diskIndex) (f secondTerm) t rfl
    (by simpa using zero)
  have id : Function.Injective diskIndex := by
    exact fun i j => (by decide : ∀ x y, diskIndex x = diskIndex y → x = y) i j
  have choose : ∀ x, 2*secondTerm x = diskIndex x^2-diskIndex x := by decide
  apply (mul_ne_zero (sub_ne_zero.mpr (fun e => ij (inj hi hj e)))
    (mul_ne_zero (sub_ne_zero.mpr (id.ne ik.symm)) (sub_ne_zero.mpr (id.ne jk.symm))))
  unfold f at r1 r2
  linear_combination 2*r2 + (1-diskIndex i-diskIndex j)*r1 -
    (z j-z k)*choose i - (z k-z i)*choose j - (z i-z j)*choose k


theorem higher_linear_row (pu : IsPrimitiveRoot u 7)
    {T : Finset (Fin 6)} (size : 2 < T.card)
    {z : Fin 6 → F} (inj : Set.InjOn z T)
    {V P : S[X]} (j : ℕ) (hj : j < 7)
    (dv : V.natDegree < 14+j) (dp : P.natDegree < 7+j)
    (unit : ∃ c : S, IsUnit c ∧ P.coeff j = curveWeight pu*c)
    (div : ∀ i ∈ T, X^7-C (algebraMap F S (z i)) ∣ V-C (curveMod (curveKappa pu i))*P) :
    False := by
  obtain ⟨c,⟨r,rfl⟩,eq⟩ := unit
  apply higher_triple_obstruction pu size inj (↑(r⁻¹)*V.coeff j) (↑(r⁻¹)*V.coeff (j+7))
  intro i hi
  have e := curve_row (by omega : P.natDegree < 14) (by omega : V.natDegree < 21)
    (div i hi) j hj
  rw [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < j+14),
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j+7),mul_zero,mul_zero,add_zero,
    add_zero,eq] at e
  change _ = curveWeight pu * _
  have inv : (↑(r⁻¹) : S)*↑r = 1 := by simp
  linear_combination (↑(r⁻¹) : S)*e + curveMod (curveKappa pu i)*curveWeight pu*inv

end
end A066023.Parametric
