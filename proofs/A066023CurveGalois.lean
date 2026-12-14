import A066023CurvePoints

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

/-- All rotations of the seventh roots extend to isometries of the
algebraic closure of the seven-adic field. -/
theorem curve_rotation_exists {u v : L} (pu : IsPrimitiveRoot u 7)
    (pv : IsPrimitiveRoot v 7) :
    ∃ σ : L ≃ₐ[ℚ] L, σ u = v ∧ ∀ x : L, ‖σ x‖ = ‖x‖ := by
  have orders (z : L) (pr : IsPrimitiveRoot z 7) (q : ℚ_[7]) (ne : q ≠ 0) :
      ∃ k : ℤ, ‖algebraMap ℚ_[7] L q‖ = ‖z-1‖^(6*k) := by
    refine ⟨q.valuation,?_⟩
    rw [PadicAlgCl.norm_extends,Padic.norm_eq_zpow_neg_valuation ne,zpow_mul,
      show ‖z-1‖^(6:ℤ) = (7:ℝ)⁻¹ by simpa using curve_pi_norm pr,zpow_neg,inv_zpow]
    norm_num
  have n := curve_conjugate_norm_of_orders orders pv pu (minpoly ℚ_[7] u)
  rw [minpoly.aeval,norm_zero,norm_eq_zero] at n
  obtain ⟨σ,e⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic u) n
  refine ⟨σ.restrictScalars ℚ,e,?_⟩
  intro x
  exact (spectralNorm_eq_of_equiv σ x).symm

def rotateInput (r : Fin 6) (a : Fin 7) : Fin 7 :=
  ⟨((r.val+1)*a.val)%7,by omega⟩

theorem curve_rotate_input {u : L} (pu : IsPrimitiveRoot u 7) (r : Fin 6) (a : Fin 7) :
    u^(rotateInput r a).val = (u^(r.val+1))^a.val := by
  unfold rotateInput
  simp only [←pow_mul]
  generalize (r.val+1)*a.val = n
  conv_rhs => rw [←Nat.mod_add_div n 7,pow_add,pow_mul,pu.pow_eq_one,one_pow,mul_one]

/-- No choice of the six local inverse branches enters the output rotation
law. Separation and the full root list force the image of each point. -/
theorem curve_grid_rotation {u : L} (pu : IsPrimitiveRoot u 7) {g A : ℚ[X]}
    {R : ℝ} {t : Fin 7 → Fin 6 → L}
    (sep : ∀ i j, i ≠ j → R < ‖curveCenters A u i - curveCenters A u j‖)
    (gt : ∀ a i, aeval (t a i) g = u^a.val)
    (near : ∀ a i, ‖t a i - curveCenters A u i‖ ≤ R)
    (roots : ∀ a : Fin 7, (g.map (algebraMap ℚ L) - C (u^a.val)).roots =
      Finset.univ.val.map (t a))
    (deg : g.natDegree = 6) (r : Fin 6) :
    ∃ σ : L ≃ₐ[ℚ] L, σ u = u^(r.val+1) ∧ (∀ x : L, ‖σ x‖ = ‖x‖) ∧
      ∀ a i, σ (t a i) = t (rotateInput r a) (exponentMul r i) := by
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu r)
  refine ⟨σ,su,iso,?_⟩
  intro a i
  have mem : σ (t a i) ∈
      (g.map (algebraMap ℚ L) - C (u^(rotateInput r a).val)).roots := by
    apply mem_roots'.mpr
    constructor
    · intro z
      have d := congrArg natDegree z
      rw [natDegree_sub_C,natDegree_map,natDegree_zero,deg] at d
      omega
    · rw [IsRoot,eval_sub,eval_map_algebraMap,aeval_algHom_apply,gt,map_pow,su,eval_C,
        curve_rotate_input pu,sub_self]
  rw [roots] at mem
  obtain ⟨j,_,e⟩ := Multiset.mem_map.mp mem
  have n : ‖σ (t a i) - curveCenters A u (exponentMul r i)‖ ≤ R := by
    have cent : σ (curveCenters A u i) = curveCenters A u (exponentMul r i) := by
      unfold curveCenters
      rw [←aeval_algHom_apply,map_pow,su,exponent_action pu]
    rw [←cent,←map_sub,iso]
    exact near a i
  have jn := near (rotateInput r a) j
  rw [e,norm_sub_rev] at jn
  have je : j = exponentMul r i := by
    by_contra diff
    exact (sep _ _ diff).not_ge ((curve_ultra _ (σ (t a i)) _).trans (max_le jn n))
  rw [←je,e]

end
end A066023.Parametric
