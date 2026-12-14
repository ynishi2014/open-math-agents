import A066023CurveClosest

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

private theorem curve_near_mul {a b c d : L} (x : ‖a-b‖ < ‖b‖)
    (y : ‖c-d‖ < ‖d‖) : ‖a*c-b*d‖ < ‖b*d‖ := by
  have ac : ‖c‖ = ‖d‖ := by
    simpa only [sub_add_cancel,max_eq_right y.le] using
      norm_add_eq_max_of_norm_ne_norm y.ne
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring,norm_mul b d]
  apply lt_of_le_of_lt (norm_add_le_max _ _)
  rw [norm_mul,norm_mul,ac]
  exact max_lt (mul_lt_mul_of_pos_right x ((norm_nonneg _).trans_lt y))
    (mul_lt_mul_of_pos_left y ((norm_nonneg _).trans_lt x))

theorem curve_near_prod (x y : L) (s : Multiset L)
    (far : ∀ t ∈ s, ‖x-y‖ < ‖y-t‖) :
    ‖(s.map (fun t => x-t)).prod - (s.map (fun t => y-t)).prod‖ <
      ‖(s.map (fun t => y-t)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons t s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    apply curve_near_mul
    · simpa only [sub_sub_sub_cancel_right] using far t (by simp)
    · exact ih (fun a ha => far a (by simp [ha]))

/-- A root-free disk forces strictly smaller variation than the value at
its center. No completeness or analytic inverse function is required. -/
theorem curve_disk_root (P : L[X]) (x y : L) (ne : P ≠ 0)
    (variation : ‖P.eval y‖ ≤ ‖P.eval x - P.eval y‖) :
    ∃ t : L, P.eval t = 0 ∧ ‖t-y‖ ≤ ‖x-y‖ := by
  by_contra! no
  have far (t : L) (ht : t ∈ P.roots) : ‖x-y‖ < ‖y-t‖ := by
    rw [norm_sub_rev y t]
    exact no t ((mem_roots ne).mp ht)
  have h := curve_near_prod x y P.roots far
  have sp := IsAlgClosed.splits P
  rw [sp.eval_eq_prod_roots x,sp.eval_eq_prod_roots y,←mul_sub,norm_mul,norm_mul] at variation
  exact variation.not_gt (mul_lt_mul_of_pos_left h (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr ne)))

/-- Six disjoint disks, each containing a point above every seventh root
of unity. The radius is common to all centers and fibers. -/
theorem curve_six_disks {g h : ℚ[X]} (deg : g.natDegree = 6)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {u : L} (pu : IsPrimitiveRoot u 7) :
    ∃ (A : ℚ[X]) (R : ℝ), 0 < R ∧
      (∀ i : Fin 6, aeval (curveCenters A u i) g = 1 ∧
        aeval (curveCenters A u i) h = u^(i.val+1)) ∧
      (∀ i j, i ≠ j → R < ‖curveCenters A u i - curveCenters A u j‖) ∧
      ∀ v : L, v^7 = 1 → ∀ i, ∃ t : L,
        aeval t g = v ∧ (aeval t h)^7 = 1 ∧ ‖t-curveCenters A u i‖ ≤ R := by
  obtain ⟨A,B,sec⟩ := curve_sections (by omega) (by omega) sm dv bad
  obtain ⟨R,pos,disj,boundaries⟩ := curve_six_boundaries pu (h := h) (A := A)
    (B := B) deg sec
  have atone (i : Fin 6) : aeval (curveCenters A u i) g = 1 :=
    (sec _ (curve_primitive_pow pu i)).1
  refine ⟨A,R,pos,fun i => ⟨atone i,(sec _ (curve_primitive_pow pu i)).2.1⟩,disj,?_⟩
  intro v hv i
  obtain ⟨b,hb,changeB⟩ := boundaries i
  let P := g.map (algebraMap ℚ L) - C v
  have ne : P ≠ 0 := by
    intro eq
    have d := congrArg natDegree eq
    unfold P at d
    rw [natDegree_sub_C,natDegree_map,natDegree_zero] at d
    omega
  have var : ‖P.eval (curveCenters A u i)‖ ≤ ‖P.eval b - P.eval (curveCenters A u i)‖ := by
    simp only [P,eval_sub,eval_map_algebraMap,eval_C,atone,sub_sub_sub_cancel_right,changeB]
    by_cases eq : v = 1
    · simp [eq]
    rw [norm_sub_rev]
    exact (curve_pi_eq (isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
      ((mem_nthRootsFinset (by decide) _).mpr hv) eq) pu).le
  obtain ⟨t,eq,near⟩ := curve_disk_root P b _ ne var
  rw [hb] at near
  have gt : aeval t g = v := sub_eq_zero.mp (by simpa only [P,eval_sub,eval_C,
    eval_map_algebraMap] using eq)
  refine ⟨t,gt,?_,near⟩
  obtain ⟨k,hk⟩ := dv
  have e := congrArg (aeval t) hk
  simp only [map_sub,map_pow,map_one,map_mul,gt,hv,sub_self,zero_mul] at e
  exact sub_eq_zero.mp e

end
end A066023.Parametric
