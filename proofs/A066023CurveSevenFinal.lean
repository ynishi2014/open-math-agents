import A066023SevenEliminate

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

theorem SevenGrid.impossible (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7)
    (dg : g.natDegree = 7) (dh : h.natDegree ≤ 20)
    {v : ℕ} (low : v ≤ 2)
    (aff : ∀ a i, aeval (D.t a (some i)) h = u^(i.val+1) * (u^a.val)^v) : False := by
  let W := D.remainder v
  have dw : W.natDegree ≤ 20 := (D.remainder_bound dg dh v).trans (by omega)
  have val (a i) := D.remainder_values pu aff a i
  have nz : W ≠ 0 := by
    intro zero
    have eq := val 0 0
    change W.eval _ = _ at eq
    rw [zero,eval_zero,curveKappa_val,Fin.val_zero,zero_add,pow_one,Fin.val_zero,pow_zero,one_pow,
      mul_one,div_self (sub_ne_zero.mpr (pu.ne_one (by decide)))] at eq
    exact zero_ne_one eq
  have rat : D.t 0 none ∈ W.roots := by
    apply (mem_roots nz).mpr
    simp only [W,SevenGrid.remainder,IsRoot,eval_mul,eval_C,eval_sub,eval_pow,
      eval_map_algebraMap,D.gt,D.origin,Fin.val_zero,pow_zero,one_pow,sub_self,mul_zero]
  obtain ⟨B,pick⟩ := D.pick_group pu ((card_roots' _).trans dw) rat
  exact B.finish pu dw low val pick

/-- Unconditional classification at input degree seven. -/
theorem classification_degree_seven {G H : ℚ[X]} (deg : G.natDegree = 7)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 := by
  by_contra bad
  obtain ⟨u,pu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L 7
  obtain ⟨D,v,low,aff⟩ := degree_seven_low deg sm dv bad pu
  have strict := (curve_singletons (by omega) (by omega) sm dv bad).1
  exact D.impossible pu deg (by omega) low aff

theorem classification_degree_seven_plus {g f : ℚ[X]} (deg : g.natDegree = 7)
    (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 := by
  have d : (-g)^7-1 ∣ (-f)^7-1 := by
    obtain ⟨q,e⟩ := dv
    exact ⟨q,by linear_combination -e⟩
  rcases classification_degree_seven (by simpa using deg) (by simpa using sm) d with h|h|h|h
  · left; linear_combination -h
  · right; left; exact neg_inj.mp h
  · right; right; left; linear_combination -h
  · right; right; right; linear_combination -h

end
end A066023.Parametric
