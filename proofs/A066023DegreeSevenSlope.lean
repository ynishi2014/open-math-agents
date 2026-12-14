import A066023DegreeSevenAffine

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable (D : SevenGrid g h u)
local notation "I" => Option (Fin 6)

theorem SevenGrid.high_slope (pu : IsPrimitiveRoot u 7) (deg : g.natDegree = 7)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {v c : ℕ} (lo : 3 ≤ v) (hv : v < 7) (hc : c < 7)
    (aff : ∀ a i, aeval (D.t a (some i)) h = u^(i.val+1) * (u^a.val)^v)
    (extra : ∀ a, aeval (D.t a none) h = (u^a.val)^c) : c = v := by
  obtain ⟨b,_,p⟩ := degree_seven_primitive_points deg sm dv bad pu
  let j : Fin 4 := ⟨v-3,by omega⟩
  have e : j.val+3 = v := by unfold j; simp; omega
  have mem : b j ∈ (g.map (algebraMap ℚ L)-C (u^(1:Fin 7).val)).roots := by
    apply mem_roots'.mpr
    constructor
    · intro z
      have d := congrArg natDegree z
      rw [natDegree_sub_C,natDegree_map,natDegree_zero,deg] at d
      omega
    · rw [IsRoot,eval_sub,eval_map_algebraMap,(p j).2.1,eval_C,Fin.val_one,pow_one,sub_self]
  rw [D.roots] at mem
  obtain ⟨i,_,eq⟩ := Multiset.mem_map.mp mem
  have out := (p j).2.2
  rw [e,←eq] at out
  cases i with
  | none =>
    rw [extra,Fin.val_one,pow_one] at out
    exact pu.pow_inj hc hv out
  | some k =>
    rw [aff,Fin.val_one,pow_one] at out
    have one := mul_right_cancel₀ (pow_ne_zero v (pu.ne_zero (by decide)))
      (out.trans (one_mul _).symm)
    exact ((curve_primitive_pow pu k).ne_one (by decide) one).elim

def SevenGrid.remainder (_D : SevenGrid g h u) (v : ℕ) :=
  C (u-1)⁻¹ * (h.map (algebraMap ℚ L) - (g.map (algebraMap ℚ L))^v)

theorem SevenGrid.remainder_bound (dg : g.natDegree = 7) (dh : h.natDegree ≤ 20) (v : ℕ) :
    (D.remainder v).natDegree ≤ max 20 (7*v) := by
  unfold remainder
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_sub_le ..).trans
  rw [natDegree_map,natDegree_pow,natDegree_map,dg,mul_comm]
  exact max_le_max dh le_rfl

theorem SevenGrid.remainder_values (pu : IsPrimitiveRoot u 7) {v : ℕ}
    (aff : ∀ a i, aeval (D.t a (some i)) h = u^(i.val+1) * (u^a.val)^v)
    (a : Fin 7) (i : Fin 6) : (D.remainder v).eval (D.t a (some i)) =
      curveIn (curveKappa pu i) * (u^a.val)^v := by
  unfold remainder
  rw [curveKappa_val,eval_mul,eval_C,eval_sub,eval_pow,eval_map_algebraMap,
    eval_map_algebraMap,aff,D.gt,div_eq_mul_inv]
  ring

theorem SevenGrid.remainder_extra {v : ℕ}
    (extra : ∀ a, aeval (D.t a none) h = (u^a.val)^v) :
    (∏ a, (X-C (D.t a none))) ∣ D.remainder v := by
  have inj : Function.Injective (fun a => D.t a none) := by
    intro a b eq
    exact congrArg Prod.fst (D.inj (a₁ := (a,none)) (a₂ := (b,none)) eq)
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
  intro a
  apply dvd_iff_isRoot.mpr
  simp only [IsRoot,remainder,eval_mul,eval_C,eval_sub,eval_pow,eval_map_algebraMap,
    extra,D.gt,sub_self,mul_zero]

end
end A066023.Parametric
