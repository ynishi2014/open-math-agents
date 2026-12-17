import A066023WideGrowth
import A066023HigherFourier

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

def wideIndices (b : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => diskIndex i^b = 1)

theorem WideCluster.size : B.group.card = 2 ∨ B.group.card = 3 ∨ B.group.card = 6 := by
  rcases B.sizes with h|h|h
  · exact Or.inl h
  · exact Or.inr (.inl h)
  · rw [h,Finset.card_univ,Fintype.card_fin]; simp

set_option maxHeartbeats 1000000 in
theorem WideCluster.indices : B.group = wideIndices B.group.card := by
  have test : ∀ s ∈ (Finset.univ : Finset (Fin 6)).powerset, 2 ≤ s.card →
      (∀ i ∈ s, ∀ j ∈ s, exponentMul i j ∈ s) → s = wideIndices s.card := by
    decide +kernel
  apply test _ (Finset.mem_powerset.mpr (Finset.subset_univ _)) B.two
  rw [B.zero]
  exact fun _ hi _ hj => D.stable hi hj

theorem WideCluster.generator : wideGenerator B.group.card ∈ B.group := by
  have t := B.two
  unfold WideCluster.group at *
  rw [B.zero] at t ⊢
  exact D.generator t

theorem wide_period (n : ℤ) :
    ∃ t : Fin 6, ∀ i, diskIndex i^n = diskIndex i^t.val := by
  let t : Fin 6 := ⟨(n%6).toNat,by omega⟩
  have e : n = (t.val:ℤ)+6*(n/6) := by dsimp [t]; omega
  refine ⟨t,fun i => ?_⟩
  conv_lhs => rw [e,zpow_add₀ (diskIndex_ne i),curve_character_six,mul_one,zpow_natCast]

theorem WideCluster.rotated {n : ℤ} (order : ‖B.scale‖ = ‖u-1‖^n)
    (j : Fin 6) (hj : j ∈ B.group) :
    curveRed (B.point hj 0) = algebraMap F K (diskIndex j ^ n) := by
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu j)
  have e : σ B.scale = D.c j-B.origin := by
    have start := B.start
    rw [B.zero] at start
    rw [←start,map_sub,B.fixed _ hj σ su,WideData.c,curve_centers_rotate D.pu D.A j σ su,
      show exponentMul j 0 = j from (by decide : ∀ t, exponentMul t 0 = t) j]
  have rot := curve_rotate_order D.pu B.field n order j σ su iso
  rw [←rot.red]
  apply congrArg curveRed
  apply curveIn_inj
  rw [B.point_val,WideCluster.coord,D.at_zero,curveInt_val,e]

theorem wide_character_table {b : ℕ} (size : b = 2 ∨ b = 3 ∨ b = 6) (n : Fin 6)
    (inj : ∀ i ∈ wideIndices b, ∀ j ∈ wideIndices b,
      diskIndex i^n.val = diskIndex j^n.val → i=j) :
    ∃ top : Bool, ∀ i ∈ wideIndices b, diskIndex i^n.val = higherCharacter top i := by
  revert inj n
  rcases size with rfl | rfl | rfl <;> decide +kernel

theorem WideCluster.character {n : ℤ} (order : ‖B.scale‖ = ‖u-1‖^n) :
    ∃ top : Bool, ∀ i ∈ B.group, diskIndex i^n = higherCharacter top i := by
  obtain ⟨t,ht⟩ := wide_period n
  have inj : ∀ i ∈ B.group, ∀ j ∈ B.group, diskIndex i^t.val = diskIndex j^t.val → i=j := by
    intro i hi j hj he
    by_contra ne
    have eq : curveRed (B.point hi 0) = curveRed (B.point hj 0) := by
      rw [B.rotated order,B.rotated order,ht,ht,he]
    rw [←sub_eq_zero,←map_sub,curveRed_zero,map_sub,B.point_sep hi hj ne] at eq
    exact lt_irrefl _ eq
  have eq := B.indices
  obtain ⟨top,e⟩ := wide_character_table B.size t (eq ▸ inj)
  exact ⟨top,fun j hj => (ht _).trans (e j (by rw [←eq]; exact hj))⟩

theorem wide_distinct {b : ℕ} (size : b = 2 ∨ b = 3 ∨ b = 6) (top : Bool) {i j : ℕ}
    (eq : higherCharacter top (wideGenerator b)^i = higherCharacter top (wideGenerator b)^j) :
    i%b = j%b := by
  have ord : higherCharacter top (wideGenerator b)^b = 1 := by
    rcases size with rfl|rfl|rfl <;> cases top <;> decide
  have table : ∀ flag : Bool, ∀ a d : Fin 6, a.val < b → d.val < b →
      higherCharacter flag (wideGenerator b)^a.val = higherCharacter flag (wideGenerator b)^d.val →
      a.val = d.val := by rcases size with rfl|rfl|rfl <;> decide +kernel
  have p : 0 < b := by omega
  exact table top ⟨i%b,by have := Nat.mod_lt i p; omega⟩ ⟨j%b,by have := Nat.mod_lt j p; omega⟩
    (Nat.mod_lt _ p) (Nat.mod_lt _ p) (by simp only [wide_mod ord]; exact eq)


end
end A066023.Parametric
