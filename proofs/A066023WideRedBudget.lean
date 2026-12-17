import A066023WideFull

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

def wideOffset (b : ℕ) (top : Bool) : ℕ := if top then 1 else b-1

theorem wide_red_table {b i : ℕ} (hb : b = 2 ∨ b = 3) (hi : i < 7*b) (top : Bool) :
    ∃ x : ℕ, x ≤ 6 ∧ wideOrder b top (x+i/7) = 0 ∧
      (∀ k : ℕ, k < 5 → k ≠ i/7 → wideOrder b top (x+k) = 0 → 7*b ≤ i%7+7*k) ∧
      ∀ l : ℕ, l < 5 → (x+l)%b = 0 → (i+7*wideOffset b top)%(7*b) ≤ i%7+7*l := by
  have tbl : ∀ a : Fin (7*b), ∀ t : Bool, ∃ x : Fin 3, wideOrder b t (x.val+a.val/7) = 0 ∧
      (∀ k : Fin 5, k.val ≠ a.val/7 → wideOrder b t (x.val+k.val) = 0 → 7*b ≤ a.val%7+7*k.val) ∧
      ∀ l : Fin 5, (x.val+l.val)%b = 0 →
        (a.val+7*wideOffset b t)%(7*b) ≤ a.val%7+7*l.val := by
    rcases hb with rfl|rfl <;> decide +kernel
  obtain ⟨x,ord,kill,tgt⟩ := tbl ⟨i,hi⟩ top
  exact ⟨x,by omega,ord,fun k hk => kill ⟨k,hk⟩,fun l hl => tgt ⟨l,hl⟩⟩

theorem WideChart.red_budget (size : B.group.card = 2 ∨ B.group.card = 3)
    {i : ℕ} (unit : (T.U.map curveRed).coeff i ≠ 0) :
    (i+7*wideOffset B.group.card T.top)%(7*B.group.card) ≤ (T.V.map curveRed).natDegree := by
  have dg : (T.U.map curveRed).natDegree < 7*B.group.card := by
    rw [T.u_red_degree]
    have := Nat.mul_le_mul_right (B.group.card+B.k) D.slope_le
    have := B.k_lt
    omega
  have sm := (le_natDegree_of_ne_zero unit).trans_lt dg
  obtain ⟨x,hx,ord,kill,tgt⟩ := wide_red_table size sm T.top
  have other (k : ℕ) (hk : k < 5) (ne : k ≠ i/7) :
      ‖curveIn (T.U.coeff (i%7+7*k))‖ ≤ ‖u-1‖^(0+1-wideOrder B.group.card T.top (x+k)) := by
    by_cases w : wideOrder B.group.card T.top (x+k) = 0
    · rw [w,Nat.sub_zero,pow_one]
      apply wide_vanish_norm D.pu (T.u_mem _)
      rw [←coeff_map]; exact coeff_eq_zero_of_natDegree_lt (dg.trans_le (kill k hk ne w))
    rw [Nat.sub_eq_zero_of_le (by omega : 0+1 ≤ wideOrder B.group.card T.top (x+k)),pow_zero]
    exact curveIn_bound _
  obtain ⟨l,hl,eq,big⟩ := T.force hx (by omega : i < 35) unit ord (by decide) other
  rw [pow_one] at big
  apply le_trans (tgt l hl eq)
  apply le_natDegree_of_ne_zero
  rw [coeff_map]
  exact fun z => big.not_ge (wide_vanish_norm D.pu (T.v_mem _) z)

theorem WideChart.red_bound :
    6*(T.V.map curveRed).natDegree ≤ 28*B.group.card+6*B.k :=
  (B.w_degree T.A.rep).1

theorem WideChart.red_low (v : D.v ≤ 2) :
    6*(T.V.map curveRed).natDegree ≤ 27*B.group.card+6*B.k := by
  have le := B.budget_extra T.A.rep (D.extra_div _)
  apply le.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  have t := natDegree_sub_le h (g^D.v)
  rw [natDegree_pow] at t
  have := Nat.mul_le_mul_right g.natDegree v
  have := D.dh; have := D.hi; have := D.degree; omega

include T in
theorem WideChart.zero_k (zero : D.v = 0) : B.k = 0 :=
  B.unit_k T.M (B.unit_input T.M zero)


end
end A066023.Parametric
