import A066023CurveRotation

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

private theorem curve_order_sum {u : L} (pu : IsPrimitiveRoot u 7)
    {A B : ℚ[X]} {q : ℚ} (q0 : q ≠ 0)
    (e : u-1 = algebraMap ℚ L q * ∏ i : Fin 6, (aeval u B - curveCenters A u i)) :
    ∃ i, ∀ j, j ≠ i → ‖aeval u B-curveCenters A u i‖ < ‖aeval u B-curveCenters A u j‖ := by
  have nz : ∀ i, aeval u B - curveCenters A u i ≠ 0 := by
    intro i hi
    have z := Finset.prod_eq_zero (s := Finset.univ)
      (f := fun j => aeval u B - curveCenters A u j) (Finset.mem_univ i) hi
    rw [z,mul_zero] at e
    exact pu.ne_one (by decide) (sub_eq_zero.mp e)
  have val (i : Fin 6) : ∃ k : ℤ, ‖aeval u B-curveCenters A u i‖ = ‖u-1‖^k := by
    have eq : aeval u (B-A.comp (X^(i.val+1))) = aeval u B - curveCenters A u i := by
      rw [map_sub,aeval_comp,map_pow,aeval_X]; rfl
    rw [←eq]
    exact curve_integer_order pu _ (eq ▸ nz i)
  choose w hw using val
  obtain ⟨a,ha⟩ := curve_rat_order pu q q0
  apply curve_unique_closest pu w a hw
  have p0 := (curve_pi_pos pu).ne'
  have power (s : Finset (Fin 6)) : ∏ i ∈ s, ‖u-1‖^(w i) = ‖u-1‖^(∑ i ∈ s, w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ p0]
  have norm := congrArg (fun x : L => ‖x‖) e
  simp only [norm_mul,norm_prod,ha,hw,power,←zpow_add₀ p0] at norm
  exact zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
    (norm.symm.trans (zpow_one _).symm)

private theorem curve_dist_rotation {u : L} (pu : IsPrimitiveRoot u 7)
    (A B : ℚ[X]) (r i : Fin 6) :
    ‖aeval (u^(r.val+1)) B - curveCenters A u (exponentMul r i)‖ =
      ‖aeval u B - curveCenters A u i‖ := by
  have h := curve_conjugate_norm (curve_primitive_pow pu r) pu
    (B - A.comp (X^(i.val+1)))
  unfold curveCenters
  rw [exponent_action pu]
  simpa only [map_sub,aeval_comp,map_pow,aeval_X] using h

/-- Each of the six disjoint disks has a witness at its boundary on which
the input polynomial changes by exactly the norm of the uniformizer. -/
theorem curve_six_boundaries {u : L} (pu : IsPrimitiveRoot u 7)
    {g h A B : ℚ[X]} (deg : g.natDegree = 6)
    (sections : ∀ x : L, IsPrimitiveRoot x 7 →
      aeval (aeval x A) g = 1 ∧ aeval (aeval x A) h = x ∧
      aeval (aeval x B) g = x ∧ aeval (aeval x B) h = x^3) :
    ∃ R : ℝ, 0 < R ∧
      (∀ i j, i ≠ j → R < ‖curveCenters A u i - curveCenters A u j‖) ∧
      ∀ i, ∃ b : L, ‖b-curveCenters A u i‖ = R ∧ ‖aeval b g - 1‖ = ‖u-1‖ := by
  have dd : (g-1).natDegree = 6 := by rw [←C_1,natDegree_sub_C,deg]
  have dn : g-1 ≠ 0 := by intro z; rw [z,natDegree_zero] at dd; omega
  have split := curve_six_split pu dd.le (A := A) (h := h)
    (fun x hx => by rw [map_sub,(sections x hx).1,map_one,sub_self])
    (fun x hx => (sections x hx).2.1)
  have ev := congrArg (eval (aeval u B)) split
  simp only [eval_map_algebraMap,map_sub,map_one,(sections u pu).2.2.1,eval_mul,eval_C,
    eval_prod,eval_sub,eval_X] at ev
  obtain ⟨i,hi⟩ := curve_order_sum pu (A := A) (B := B) (leadingCoeff_ne_zero.mpr dn) ev
  let c := curveCenters A u
  let b := aeval u B
  let R := ‖b-c i‖
  have dif : b ≠ c i := by
    intro eq
    have same := congrArg (fun t => aeval t g) eq
    change aeval (aeval u B) g = aeval (aeval (u^(i.val+1)) A) g at same
    rw [(sections _ pu).2.2.1,(sections _ (curve_primitive_pow pu i)).1] at same
    exact pu.ne_one (by decide) same
  refine ⟨R,norm_pos_iff.mpr (sub_ne_zero.mpr dif),?_,?_⟩
  · intro j k hne
    obtain ⟨r,hr⟩ := exponent_transitive i j
    have sur : Function.Surjective (exponentMul r) :=
      Finite.surjective_of_injective (fun _ _ => exponent_injective r _ _)
    obtain ⟨l,hl⟩ := sur k
    have li : l ≠ i := by intro eq; subst l; exact hne (hr.symm.trans hl)
    have iso := curve_isometry pu A r i l
    rw [hr,hl] at iso
    rw [iso]
    have hlt : R < ‖b-c l‖ := hi l li
    have urm := curve_ultra b (c i) (c l)
    exact (lt_max_iff.mp (hlt.trans_le urm)).resolve_left (lt_irrefl R)
  · intro j
    obtain ⟨r,hr⟩ := exponent_transitive i j
    refine ⟨aeval (u^(r.val+1)) B,?_,?_⟩
    · rw [←hr]; exact curve_dist_rotation pu A B r i
    · rw [(sections _ (curve_primitive_pow pu r)).2.2.1]
      exact curve_pi_eq (curve_primitive_pow pu r) pu

end
end A066023.Parametric
