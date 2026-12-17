import A066023WideFiberDegree

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u y : L}

/-- At a nonzero root the terms of a polynomial cannot have pairwise
different norms. Two of them control a power of the radius. -/
theorem wide_order_bound (pu : IsPrimitiveRoot u 7)
    (py : IsIntegral ℚ⟮u⟯ y) (ny : y ≠ 0) (deg : (minpoly ℚ⟮u⟯ y).natDegree ≤ 5) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 5 ∧ ∃ t : ℤ, ‖y‖^m = ‖u-1‖^t := by
  let K := ℚ⟮u⟯
  let P := minpoly K y
  have nz : P ≠ 0 := minpoly.ne_zero py
  have ne := support_nonempty.mpr nz
  let a (i : ℕ) := algebraMap K L (P.coeff i)
  have an (i) (hi : i ∈ P.support) : a i ≠ 0 :=
    (_root_.map_ne_zero (algebraMap K L)).mpr (mem_support_iff.mp hi)
  by_contra none
  have diff (i) (hi : i ∈ P.support) (j) (hj : j ∈ P.support) (lt : i < j)
      (eq : ‖a i*y^i‖ = ‖a j*y^j‖) : False := by
    obtain ⟨t,e⟩ := curve_field_order pu
      (show a i / a j ∈ K from div_mem (P.coeff i).property (P.coeff j).property)
      (div_ne_zero (an i hi) (an j hj))
    have ub : j ≤ 5 := (le_natDegree_of_mem_supp _ hj).trans deg
    refine none ⟨j-i,by omega,by omega,t,?_⟩
    rw [←e,norm_div,eq_div_iff (norm_ne_zero_iff.mpr (an j hj))]
    rw [norm_mul,norm_mul,norm_pow,norm_pow] at eq
    apply mul_right_cancel₀ (pow_ne_zero i (norm_ne_zero_iff.mpr ny))
    rw [eq, mul_right_comm,←pow_add,Nat.sub_add_cancel lt.le,mul_comm]
  have unique : (P.support : Set ℕ).Pairwise
      (fun i j => ‖a i*y^i‖ ≠ ‖a j*y^j‖) := by
    intro i hi j hj ne' eq
    rcases lt_or_gt_of_ne ne' with lt | gt
    · exact diff _ hi _ hj lt eq
    · exact diff _ hj _ hi gt eq.symm
  have exp : aeval y P = ∑ i ∈ P.support, a i*y^i := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp [a]
  have zero : aeval y P = 0 := minpoly.aeval K y
  obtain ⟨i,hi⟩ := ne
  have le := Finset.le_sup' (f := fun i => ‖a i*y^i‖) hi
  rw [←norm_sum_eq_sup'_of_pairwise_ne (show P.support.Nonempty from ⟨i,hi⟩) unique,←exp,zero,norm_zero] at le
  exact (norm_pos_iff.mpr (mul_ne_zero (an _ hi) (pow_ne_zero _ ny))).not_ge le

theorem WideData.relative_order {g h : ℚ[X]} {v x : L} (D : WideData g h v)
    (pu : IsPrimitiveRoot u 7) (gx : aeval x g = u)
    (mem : y ∈ (ℚ⟮u⟯)⟮x⟯) (ny : y ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 5 ∧ ∃ t : ℤ, ‖y‖^m = ‖u-1‖^t := by
  let K := ℚ⟮u⟯
  let E := K⟮x⟯
  obtain ⟨ix,le⟩ := D.point_degree pu gx
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional ix
  let z : E := ⟨y,mem⟩
  have int : IsIntegral K y := (IsIntegral.map E.val (Algebra.IsIntegral.isIntegral z))
  apply wide_order_bound pu int ny
  rw [show minpoly K y = minpoly K z from minpoly.algHom_eq E.val E.val.injective z]
  exact (minpoly.natDegree_le (A := K) z).trans le

theorem WideData.relative_gap {g h : ℚ[X]} {v x : L} (D : WideData g h v)
    (pu : IsPrimitiveRoot u 7) (gx : aeval x g = u)
    (mem : y ∈ (ℚ⟮u⟯)⟮x⟯) (lt : ‖y‖ < 1) : ‖y‖^5 ≤ ‖u-1‖ := by
  by_cases ny : y = 0
  · simp [ny]
  obtain ⟨m,pm,le,t,e⟩ := D.relative_order pu gx mem ny
  have anti := zpow_right_strictAnti₀ (curve_pi_pos pu) (curve_pi_small pu)
  have less := pow_lt_one₀ (norm_nonneg _) lt pm.ne'
  rw [e] at less
  have pos : 0 < t := anti.lt_iff_gt.mp (by simpa using less)
  apply (pow_le_pow_of_le_one (norm_nonneg _) lt.le le).trans
  rw [e]
  simpa using anti.antitone (show 1 ≤ t by omega)

end
end A066023.Parametric
