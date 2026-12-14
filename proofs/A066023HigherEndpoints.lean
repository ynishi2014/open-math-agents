import A066023HigherSurvive

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven

local notation "K" => CurveResidue

theorem HigherCluster.shift_input (M : B.Model) (m : F) :
    (higherShift m (B.input M)).natDegree ≤ 9 ∧
    ((higherShift m (B.input M)).map curveRed).natDegree = B.group.card+B.k := by
  constructor
  · apply (higher_shift_degree ..).trans
    rw [←natDegree_map_eq_of_injective curveIn_inj (B.input M),B.link (B.input_eval M)]
    apply (natDegree_C_mul_le ..).trans
    rw [curveScale,natDegree_comp,natDegree_map]
    exact (Nat.mul_le_mul D.hi (show (C B.origin+C B.scale*X).natDegree ≤ 1 by compute_degree)).trans
      (by decide : 9*1 ≤ 9)
  · rw [higher_shift_map,natDegree_comp,natDegree_X_add_C,mul_one,B.input_degree]

theorem HigherCluster.low_index {M : B.Model} (A : B.Output M)
    (full : B.group = Finset.univ) (m : F) :
    ((higherShift m (B.input M)).map curveRed).natTrailingDegree ≤ 6 := by
  let Y := (higherShift m (B.input M)).map curveRed
  have dy : Y.natDegree = 6+B.k := by
    unfold Y
    rw [(B.shift_input M m).2,full,Finset.card_univ,Fintype.card_fin]
  have le : Y.natDegree ≤ 9 := natDegree_map_le.trans (B.shift_input M m).1
  have yn : Y ≠ 0 := by intro e; rw [e,natDegree_zero] at dy; omega
  by_contra! big
  have div : X^7 ∣ Y := X_pow_dvd_iff.mpr
    fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le big)
  obtain ⟨R,hr⟩ := div
  have nz : X^7*R ≠ 0 := hr ▸ yn
  have rn := right_ne_zero_of_mul nz
  rw [hr,natDegree_mul (pow_ne_zero _ X_ne_zero) rn,natDegree_X_pow] at le
  let Q := X*R-C (curveRed (B.mu M))
  have dq : Q.natDegree ≤ 3 := (natDegree_sub_le ..).trans (by
    rw [natDegree_C,natDegree_mul X_ne_zero rn,natDegree_X]; omega)
  have qn : Q ≠ 0 := by
    intro eq
    have e := congrArg natDegree (sub_eq_zero.mp eq)
    rw [natDegree_C,natDegree_mul X_ne_zero rn,natDegree_X] at e; omega
  let z (i) := algebraMap F K (A.z i-m)
  have mem (i) : i ∈ B.group := by simp [full]
  have inj : Function.Injective z := fun i j h => A.inj (mem i) (mem j)
    (sub_left_inj.mp ((algebraMap F K).injective h))
  have sub : Finset.univ.image z ⊆ Q.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have val : Y.eval (z i) = curveRed (B.mu M) := by
      unfold Y z
      rw [higher_shift_map,eval_comp,eval_add,eval_X,eval_C,map_sub,sub_add_cancel,
        ←A.origin i (mem i),eval_map,eval₂_at_apply,HigherCluster.input,eval_add,
        B.vanish M,zero_add,eval_C]
    rw [hr,eval_mul,eval_pow,eval_X,show z i^7=z i by unfold z; rw [←map_pow,ZMod.pow_card]] at val
    rw [Multiset.mem_toFinset,mem_roots qn,IsRoot]
    unfold Q
    rw [eval_sub,eval_mul,eval_X,eval_C,val,sub_self]
  have lim := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans dq))
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at lim
  omega

end
end A066023.Parametric
