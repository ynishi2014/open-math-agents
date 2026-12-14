import A066023HigherContact

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherCluster.zero_rep {M : B.Model} (A : B.Output M) (zero : D.v = 0) :
    B.Rep (h-1) (u-1)⁻¹ A.V := by
  have r := A.rep
  unfold HigherCluster.wScale at r
  rwa [zero,pow_zero,pow_zero,one_div] at r

theorem HigherCluster.zero_degrees {M : B.Model} (A : B.Output M) (zero : D.v = 0) :
    7 ≤ (A.V.map curveRed).natDegree ∧ (A.V.map curveRed).natDegree < 49 := by
  have le := B.small_slope A (by rw [zero,zero_mul]; decide)
  rw [zero,zero_mul,zero_add] at le
  refine ⟨le,(natDegree_map_le.trans (B.w_degree A.rep).2.2).trans_lt ?_⟩
  have := D.hi
  omega

/-- If the constant level vanished after normalization, every center
would consume at least six roots of the derivative, which has degree at most 25. -/
theorem HigherCluster.unit_input (M : B.Model) (zero : D.v = 0) :
    ‖M.coeff‖ = 1 := by
  apply le_antisymm _ (B.large_norm M)
  by_contra! gt
  have mu : curveRed (B.mu M) = 0 := by
    rw [curveRed_zero,HigherCluster.mu,curveInt_val,norm_inv]
    exact inv_lt_one_of_one_lt₀ gt
  obtain ⟨A⟩ := B.output M
  obtain ⟨lb,ub⟩ := B.zero_degrees A zero
  obtain ⟨Q,d,ne,le,rep,ev⟩ := B.normalize_derivative (B.zero_rep A zero) (by omega) ub
  have hi := B.main_mem
  obtain ⟨U,T,w,_,eq,unit,_,contact⟩ := B.contact A zero le ev hi
  let z := curveRed (B.point hi 0)
  have lin : X-C z ∣ (B.input M).map curveRed := by
    rw [HigherCluster.input,Polynomial.map_add,Polynomial.map_C,mu,C_0,add_zero,eq,
      Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact dvd_mul_right _ _
  have dv : (X-C z)^6 ∣ Q.map curveRed*(U.map curveRed)^7 := by
    have dd := (pow_dvd_pow (X-C z) (by decide : 6 ≤ 7)).trans contact
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd lin 6) _) _) _)).mp dd
  have un : ¬ IsRoot (U.map curveRed) z := by
    unfold z
    rw [IsRoot,eval_map,eval₂_at_apply]
    exact (unit.map curveRed).ne_zero
  have cop : IsCoprime (X-C z) (U.map curveRed) :=
    curve_coprime_unit_eval _ _ (isUnit_iff_ne_zero.mpr un)
  have qd := (IsCoprime.pow cop).dvd_of_dvd_mul_right dv
  have lower : 5 < rootMultiplicity z (Q.map curveRed) :=
    lt_of_not_ge (fun t => (rootMultiplicity_le_iff ne _ _).mp t qd)
  have deg := (B.open_order rep ne hi).trans (natDegree_derivative_le _)
  rw [←C_1 (R := ℚ),natDegree_sub_C] at deg
  unfold z at lower
  have := D.hi
  have := D.dh
  omega

theorem HigherCluster.pair_eight (size : B.group.card = 2) (deg : g.natDegree = 8) :
    B.k = 0 ∧ D.v = 0 := by
  have k := B.extra_bound
  rw [size,deg] at k
  have kz : B.k = 0 := by omega
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  have e := (B.w_degree A.rep).2.1
  rw [size,deg] at e
  have s := D.slope_le
  have le := B.small_slope A (by rw [size,kz]; omega)
  rw [size,kz] at le
  omega

end
end A066023.Parametric
