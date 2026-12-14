import A066023DegreeSevenBranch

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

theorem SevenGrid.sparse (pu : IsPrimitiveRoot u 7) (small : h.natDegree < 24) :
    ∃ (i : Fin 6) (v : ℕ), v < 7 ∧ ∀ a,
      aeval (D.t a (some i)) h = u^(i.val+1) * (u^a.val)^v := by
  choose B orig far using fun i : Fin 6 => D.branch pu (some i)
  let H := h.map (algebraMap ℚ L) - 1
  have sep (i j : Fin 6) (ne : i ≠ j) : ‖(B i).l‖ ≤ ‖(B i).c-(B j).c‖ := by
    rw [orig,orig]
    exact far _ _ (by simpa using ne.symm)
  have low : H.natDegree < 24 := by unfold H; rw [←C_1,natDegree_sub_C,natDegree_map]; exact small
  obtain ⟨i,sparse⟩ := curve_sparse_open (c := fun i => (B i).c) (r := fun i => ‖(B i).l‖)
    sep H.roots ((card_roots' _).trans_lt low)
  have label (a) : ∃ f : Fin 7, aeval (D.t a (some i)) h = u^f.val := by
    obtain ⟨j,hj,e⟩ := pu.eq_pow_of_pow_eq_one (D.ht a (some i))
    exact ⟨⟨j,hj⟩,e.symm⟩
  choose f lab using label
  obtain ⟨v,aff⟩ := curve_sparse_affine pu (B i) h f lab sparse
  have e0 := pu.pow_inj (f 0).isLt (by omega : i.val+1 < 7) ((lab 0).symm.trans (D.base i))
  refine ⟨i,v.val,v.val_lt,fun a => ?_⟩
  rw [lab,←pow_mul,←pow_add]
  apply curve_exp_mod pu
  simpa [e0,mul_comm] using aff a

theorem SevenGrid.affine (pu : IsPrimitiveRoot u 7) (deg : g.natDegree = 7)
    (small : h.natDegree < 24) :
    ∃ v c : ℕ, v < 7 ∧ c < 7 ∧
      (∀ a i, aeval (D.t a (some i)) h = u^(i.val+1) * (u^a.val)^v) ∧
      (∀ a, aeval (D.t a none) h = (u^a.val)^c) := by
  obtain ⟨i,v,hv,aff⟩ := D.sparse pu small
  obtain ⟨c,hc,at1⟩ := pu.eq_pow_of_pow_eq_one (D.ht 1 none)
  refine ⟨v,c,hv,hc,?_,?_⟩
  · intro a j
    obtain ⟨s,rfl⟩ := exponent_transitive i j
    obtain ⟨b,rfl⟩ := rotateInput_surj s a
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu s)
    have e := congrArg σ (aff b)
    rw [←aeval_algHom_apply,D.move pu deg s σ su iso,Option.map_some,map_mul,map_pow,
      map_pow,map_pow,su,←exponent_action pu,←curve_rotate_input pu] at e
    exact e
  · intro a
    by_cases zero : a = 0
    · simp [zero,D.origin]
    have ex : ∃ s : Fin 6, rotateInput s 1 = a :=
      (by decide : ∀ a : Fin 7, a ≠ 0 → ∃ s : Fin 6, rotateInput s 1 = a) a zero
    obtain ⟨s,rfl⟩ := ex
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu s)
    have e := congrArg σ at1
    rw [←aeval_algHom_apply,D.move pu deg s σ su iso,Option.map_none,map_pow,su] at e
    rw [curve_rotate_input pu,Fin.val_one,pow_one]
    exact e.symm

theorem degree_seven_affine (deg : g.natDegree = 7)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    ∃ (D : SevenGrid g h u) (v c : ℕ), v < 7 ∧ c < 7 ∧
      (∀ a i, aeval (D.t a (some i)) h = u^(i.val+1) * (u^a.val)^v) ∧
      (∀ a, aeval (D.t a none) h = (u^a.val)^c) := by
  obtain ⟨D⟩ := degree_seven_grid deg sm dv bad pu
  have strict := (curve_singletons (by omega) (by omega) sm dv bad).1
  exact ⟨D,D.affine pu deg (by omega)⟩

end
end A066023.Parametric
