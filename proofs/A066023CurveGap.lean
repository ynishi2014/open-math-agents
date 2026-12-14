import A066023CurveSimple

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u : L} (D : HigherData g h u)

theorem HigherData.open_bound (i : Fin 6) (r : ℝ)
    (sep : ∀ j, j ≠ i → r ≤ ‖D.c j-D.c i‖) (P : ℚ[X]) :
    6*(curveOpen (P.map (algebraMap ℚ L)).roots (D.c i) r).card ≤ P.natDegree := by
  let s := (P.map (algebraMap ℚ L)).roots
  have all (a b : Fin 6) (ne : a ≠ b) : r ≤ ‖D.c a-D.c b‖ := by
    obtain ⟨k,rfl⟩ := exponent_transitive b i
    rw [HigherData.c,←curve_isometry D.pu D.A k a b]
    exact sep _ (fun e => ne (exponent_injective k _ _ e))
  have same (j) : (curveOpen s (D.c j) r).card = (curveOpen s (D.c i) r).card := by
    obtain ⟨k,rfl⟩ := exponent_transitive j i
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
    unfold curveOpen HigherData.c s
    conv_rhs => rw [←curve_rational_roots_map P σ,←curve_centers_rotate D.pu D.A k σ su,
      Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,←map_sub,iso]
  have le := (curve_open_sum (r := fun _ => r) (c := D.c) all s).trans (card_roots' _)
  simpa only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,natDegree_map]
    using le

theorem HigherData.extra_far (i : Fin 6) (r : ℝ)
    (sep : ∀ j, j ≠ i → r ≤ ‖D.c j-D.c i‖) :
    ∀ t ∈ D.extra, r ≤ ‖D.c i-t‖ := by
  have le := D.open_bound i r sep D.J
  have zero : (curveOpen D.extra (D.c i) r).card = 0 := by
    have := D.hi
    have := D.degree
    unfold extra
    omega
  intro t ht
  rw [norm_sub_rev]
  by_contra! lt
  have m : t ∈ curveOpen D.extra (D.c i) r := Multiset.mem_filter.mpr ⟨ht,lt⟩
  rw [Multiset.card_eq_zero.mp zero] at m
  exact Multiset.notMem_zero _ m

theorem HigherData.sparse (i : Fin 6) (r : ℝ)
    (sep : ∀ j, j ≠ i → r ≤ ‖D.c j-D.c i‖) :
    (curveOpen (h.map (algebraMap ℚ L)-1).roots (D.c i) r).card ≤ 3 := by
  obtain ⟨P,hP⟩ := D.div
  have hn : h-1 ≠ 0 := by
    intro e
    have he := congrArg (aeval (D.c i)) e
    rw [map_sub,map_one,map_zero,(D.center i).2] at he
    exact (curve_primitive_pow D.pu i).ne_one (by decide) (sub_eq_zero.mp he)
  have mn : (h-1).map (algebraMap ℚ L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr hn
  have small : P.natDegree < 24 := by
    have d := congrArg natDegree hP
    rw [hP] at hn
    rw [←C_1,natDegree_sub_C,natDegree_mul D.nz (right_ne_zero_of_mul hn)] at d
    have := D.hi
    have := D.degree
    have := D.dh
    omega
  have empty : curveOpen D.extra (D.c i) r = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨mem,lt⟩ := Multiset.mem_filter.mp hx
    rw [norm_sub_rev] at lt
    exact (D.extra_far i r sep _ mem).not_gt lt
  rw [hP,Polynomial.map_mul] at mn
  rw [←Polynomial.map_one (algebraMap ℚ L),←Polynomial.map_sub,hP,Polynomial.map_mul,
    roots_mul mn,curveOpen,Multiset.filter_add,←curveOpen,empty,zero_add,←curveOpen]
  have := D.open_bound i r sep P
  omega

theorem HigherData.radius_gap (i : Fin 6) {l : L} (lm : l ∈ ℚ⟮u⟯)
    (sep : ∀ j, j ≠ i → ‖l‖ < ‖D.c j-D.c i‖) (j) (ne : j ≠ i) :
    ‖l‖/‖u-1‖ ≤ ‖D.c j-D.c i‖ := by
  have p := (norm_nonneg _).trans_lt (sep j ne)
  have e := curve_field_gap D.pu
    (div_mem lm (sub_mem (curve_centers_mem D.A j u) (curve_centers_mem D.A i u)))
    (by rw [norm_div,div_lt_iff₀ p,one_mul]; exact sep j ne)
  rw [norm_div,div_le_iff₀ p,mul_comm] at e
  exact (div_le_iff₀ (curve_pi_pos D.pu)).mpr e

end
end A066023.Parametric
