import A066023WideRedBudget

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (T : WideChart B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideChart.shifted (nz : B.k ≠ 0 ∨ T.c ≠ 1) (j : ℕ) (hj : j ≤ D.v) :
    (T.U.map curveRed).coeff (D.v*B.k+j*B.group.card) ≠ 0 := by
  obtain ⟨a,na,e⟩ : ∃ a : K, a ≠ 0 ∧ T.P.map curveRed =
        X^B.k * (X^B.group.card+C a) := by
    by_cases z : B.k = 0
    · refine ⟨T.c-1,sub_ne_zero.mpr (nz.resolve_left (not_not.mpr z)),?_⟩
      rw [T.p_shape,z,pow_zero,one_mul,add_zero,map_sub,map_one]; ring
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    rw [T.p_shape,T.nonunit z,C_0,add_zero,map_neg,map_one,pow_add]; ring
  have exp : (X^B.group.card+C a)^D.v = expand K B.group.card ((X+C a)^D.v) := by
    rw [map_pow,map_add,expand_X,expand_C]
  rw [WideChart.U,Polynomial.map_pow,e,mul_pow,←pow_mul,Nat.mul_comm B.k,exp,
    Nat.add_comm,coeff_X_pow_mul,coeff_expand_mul (Nat.lt_of_lt_of_le (by decide : 0 < 2) B.two),
    coeff_X_add_C_pow]
  apply mul_ne_zero (pow_ne_zero _ na)
  rw [Ne,CharP.cast_eq_zero_iff K 7]
  have table : ∀ v i : Fin 4, i.val ≤ v.val → ¬7 ∣ v.val.choose i.val := by decide
  exact table ⟨D.v,Nat.lt_succ_of_le D.slope_le⟩ ⟨j,Nat.lt_succ_of_le (hj.trans D.slope_le)⟩ hj

def wideTypes (b k v : ℕ) (top mono : Bool) : Prop :=
  (b = 2 ∧ v ≤ 1 ∧ (v = 0 → k = 0)) ∨
  (b = 3 ∧ ((top = true ∧ (v = 1 ∨ (k = 0 ∧ (v = 0 ∨ v = 2)))) ∨
    (top = false ∧ v = 3 ∧ mono = true)))

set_option maxHeartbeats 3000000 in
theorem wide_type_table {b k v : ℕ} (hb : b = 2 ∨ b = 3) (hk : k < b)
    (hv : v ≤ 3) (top mono : Bool) (zero : v = 0 → k = 0)
    (single : mono = true → k = 0) (budget : ∀ j ≤ v, (j = v ∨ mono = false) →
      6*((v*k+j*b+7*wideOffset b top)%(7*b)) ≤ (if v ≤ 2 then 27 else 28)*b+6*k) :
    wideTypes b k v top mono := by
  have test : ∀ t m : Bool, ∀ r : Fin 3, ∀ s : Fin 4, r.val < b →
      (s.val = 0 → r.val = 0) → (m = true → r.val = 0) →
      (∀ a : Fin 4, a.val ≤ s.val → (a.val = s.val ∨ m = false) →
       6*((s.val*r.val+a.val*b+7*wideOffset b t)%(7*b)) ≤
       (if s.val ≤ 2 then 27 else 28)*b+6*r.val) → wideTypes b r.val s.val t m := by
    unfold wideTypes
    intro t m; rcases hb with rfl|rfl <;> cases t <;> cases m <;> decide +kernel
  exact test top mono ⟨k,by omega⟩ ⟨v,by omega⟩ hk zero single (fun a => budget a.val)

theorem WideChart.types (hb : B.group.card = 2 ∨ B.group.card = 3) :
    wideTypes B.group.card B.k D.v T.top (decide (B.k = 0 ∧ T.c = 1)) := by
  apply wide_type_table hb B.k_lt D.slope_le _ _ T.zero_k (fun e => (of_decide_eq_true e).1)
  intro j hj hit
  have good : (T.U.map curveRed).coeff (D.v*B.k+j*B.group.card) ≠ 0 := by
    rcases hit with rfl | e
    · rw [add_comm,←Nat.mul_add]; exact T.u_top
    · apply T.shifted _ j hj
      by_contra! bad
      simp [bad] at e
  apply (Nat.mul_le_mul_left 6 (T.red_budget hb good)).trans
  split
  · exact T.red_low (by assumption)
  · exact T.red_bound


end
end A066023.Parametric
