import A066023WideTails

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

theorem WideChart.force {m x d : ℕ} (hx : x ≤ 6) (hm : m < 35)
    (unit : (T.U.map curveRed).coeff m ≠ 0)
    (ord : wideOrder B.group.card T.top (x+m/7) = d) (hd : d ≤ 5)
    (other : ∀ k : ℕ, k < 5 → k ≠ m/7 →
      ‖curveIn (T.U.coeff (m%7+7*k))‖ ≤ ‖u-1‖^(d+1-wideOrder B.group.card T.top (x+k))) :
    ∃ l : ℕ, l < 5 ∧ (x+l)%B.group.card = 0 ∧
      ‖u-1‖^(d+1) < ‖curveIn (T.V.coeff (m%7+7*l))‖ := by
  let j : Fin 5 := ⟨m/7,by omega⟩
  obtain ⟨a,eq,ub⟩ := wide_force D.pu B.size T.top hx
    (T.row (Nat.mod_lt m (by decide : 0 < 7)) x) j
    (by change (T.U.map curveRed).coeff (m%7+7*(m/7)) ≠ 0; rwa [Nat.mod_add_div]) ord hd
    (fun k ne => other k.val k.isLt (fun e => ne (Fin.ext e)))
  exact ⟨a.val,a.isLt,eq,ub⟩

theorem WideChart.force_tail {m x d : ℕ} (hx : x ≤ 6) (hm : m < 35)
    (unit : (T.U.map curveRed).coeff m ≠ 0)
    (ord : wideOrder B.group.card T.top (x+m/7) = d) (hd : d ≤ 5)
    {up : Bool} (bound : WideTail u T.U up m)
    (check : ∀ k : ℕ, k < 5 → k ≠ m/7 →
      d+1 ≤ wideWeight up m (m%7+7*k)+wideOrder B.group.card T.top (x+k)) :
    ∃ l : ℕ, l < 5 ∧ (x+l)%B.group.card = 0 ∧
      ‖u-1‖^(d+1) < ‖curveIn (T.V.coeff (m%7+7*l))‖ := by
  apply T.force hx hm unit ord hd
  intro k hk diff
  exact (bound _).trans (pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small D.pu).le
    (by have := check k hk diff; omega))

theorem WideChart.u_top : (T.U.map curveRed).coeff (D.v*(B.group.card+B.k)) ≠ 0 := by
  rw [←T.u_red_degree]
  apply leadingCoeff_ne_zero.mpr
  rw [WideChart.U,Polynomial.map_pow]
  exact pow_ne_zero D.v (B.input_ne T.M)

include T in
theorem WideChart.no_full (six : B.group.card = 6) : False := by
  obtain ⟨m,hm,nz,bound⟩ : ∃ m : ℕ, m < 35 ∧ (T.U.map curveRed).coeff m ≠ 0 ∧
      WideTail u T.U T.top m := by
    cases flag : T.top
    · obtain ⟨m,sm,nz,t⟩ := T.low
      exact ⟨m,by omega,nz,t⟩
    · have ub := (natDegree_map_le (p := T.U) (f := curveRed)).trans T.u_degree
      rw [T.u_red_degree] at ub
      exact ⟨_,by exact ub.trans_lt (by decide),T.u_top,T.u_high⟩
  let d := wideOrder B.group.card T.top (1+m/7)
  have hd : d ≤ 5 := by unfold d wideOrder; rw [six]; cases T.top <;> simp; omega
  have check (k : ℕ) (hk : k < 5) (ne : k ≠ m/7) :
      d+1 ≤ wideWeight T.top m (m%7+7*k)+wideOrder B.group.card T.top (1+k) := by
    have test : ∀ a : Fin 35, ∀ l : Fin 5, ∀ t : Bool, l.val ≠ a.val/7 →
        wideOrder 6 t (1+a.val/7)+1 ≤ wideWeight t a.val (a.val%7+7*l.val)+wideOrder 6 t (1+l.val) := by
      decide +kernel
    unfold d; rw [six]; exact test ⟨m,hm⟩ ⟨k,hk⟩ T.top ne
  obtain ⟨l,hl,e,_⟩ := T.force_tail (by decide : 1 ≤ 6) hm nz rfl hd bound check
  rw [six] at e
  omega


end
end A066023.Parametric
