import A066023SevenFull

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "S" => CurveModSeven
variable {u : L}

private def bin2 (i : Fin 6) : F := (i.val+1).choose 2
private def bin3 (i : Fin 6) : F := (i.val+1).choose 3

private theorem weighted_kappa (pu : IsPrimitiveRoot u 7) (i : Fin 6) :
    let t := curveMod (curveRoot pu)-1
    t^3*curveMod (curveKappa pu i) = algebraMap F S (diskIndex i)*t^3 +
      algebraMap F S (bin2 i)*t^4 + algebraMap F S (bin3 i)*t^5 := by
  intro t
  have nil : t^6 = 0 := (curve_nil_index pu 6).mpr le_rfl
  have n7 : t^7 = 0 := by rw [pow_succ t 6,nil,zero_mul]
  have n8 : t^8 = 0 := by rw [pow_succ t 7,n7,zero_mul]
  have h : curveMod (curveKappa pu i) = ∑ j ∈ Finset.range (i.val+1), (t+1)^j := by
    simp [curveKappa,t]
  rw [h]
  unfold diskIndex bin2 bin3
  simp only [map_add,map_one,map_natCast]
  fin_cases i <;> norm_num [Finset.sum_range_succ,Nat.choose] <;> ring_nf <;>
    simp [nil,n7,n8]

theorem seven_triple_obstruction (pu : IsPrimitiveRoot u 7)
    {T : Finset (Fin 6)} (size : 2 < T.card)
    {z : Fin 6 → F} (inj : Set.InjOn z T)
    (a b : S)
    (row : ∀ i ∈ T, a+b*algebraMap F S (z i) =
      (curveMod (curveRoot pu)-1)^3 * curveMod (curveKappa pu i)) : False := by
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp size
  let t := curveMod (curveRoot pu)-1
  let f (l : Fin 6 → F) := (z j-z k)*l i+(z k-z i)*l j+(z i-z j)*l k
  have zero : algebraMap F S (f diskIndex)*t^3 + algebraMap F S (f bin2)*t^4 +
      algebraMap F S (f bin3)*t^5 = 0 := by
    have r (l) (hl : l ∈ T) := (row l hl).trans (weighted_kappa pu l)
    unfold f t
    have x := r i hi
    have y := r j hj
    have w := r k hk
    simp only [map_add,map_sub,map_mul]
    linear_combination -(algebraMap F S (z j)-algebraMap F S (z k))*x -
      (algebraMap F S (z k)-algebraMap F S (z i))*y -
      (algebraMap F S (z i)-algebraMap F S (z j))*w
  obtain ⟨r1,r2,_⟩ := curve_trace_independent pu _ _ _ _ rfl zero
  have id : Function.Injective diskIndex := by
    exact fun i j => (by decide : ∀ x y, diskIndex x = diskIndex y → x = y) i j
  have choose : ∀ x, 2*bin2 x = diskIndex x^2-diskIndex x := by decide
  apply (mul_ne_zero (sub_ne_zero.mpr (fun e => ij (inj hi hj e)))
    (mul_ne_zero (sub_ne_zero.mpr (id.ne ik.symm)) (sub_ne_zero.mpr (id.ne jk.symm))))
  unfold f at r1 r2
  linear_combination 2*r2 + (1-diskIndex i-diskIndex j)*r1 -
    (z j-z k)*choose i - (z k-z i)*choose j - (z i-z j)*choose k

theorem seven_triple_zero (pu : IsPrimitiveRoot u 7) {V : CurveO[X]} {N : ℕ}
    (bound : N ≤ 10) (growth : coeffGrowth V N ‖u-1‖)
    {T : Finset (Fin 6)} (size : 2 < T.card) {z : Fin 6 → F} (inj : Set.InjOn z T)
    (fine : ∀ i ∈ T, X^7-C (algebraMap F S (z i)) ∣
      V.map curveMod-C (curveMod (curveKappa pu i))*1) : False := by
  let t := curveMod (curveRoot pu)-1
  have van : t^3*(V.map curveMod).coeff 14 = 0 := by
    unfold t
    rw [coeff_map,←map_one curveMod,←map_sub,←map_pow,←map_mul,curveMod_zero,
      map_mul,map_pow,map_sub,map_one,norm_mul,norm_pow,←curve_pi_norm pu]
    change ‖u-1‖^3 * _ ≤ _
    apply (mul_le_mul_of_nonneg_left (growth 14) (by positivity : 0 ≤ ‖u-1‖^3)).trans
    rw [←pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le (by omega)
  apply seven_triple_obstruction pu size inj (t^3*(V.map curveMod).coeff 0)
    (t^3*(V.map curveMod).coeff 7)
  intro i hi
  have dv : (V.map curveMod).natDegree < 21 :=
    (curve_growth_degrees pu growth).2.trans_lt (by omega)
  have e := curve_top_row (P := (1:S[X])) (by simp) dv (fine i hi)
  simp only [natDegree_one,zero_add,leadingCoeff_one,mul_one] at e
  change _ = t^3 * _
  linear_combination t^3*e - (algebraMap F S (z i))^2*van

end
end A066023.Parametric
