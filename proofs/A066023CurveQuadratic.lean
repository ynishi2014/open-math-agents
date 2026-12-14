import A066023CurveResidue

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

/-- Cleared quadratic interpolation. Keeping all denominators cleared
makes it sufficient to know residues of values at the four points. -/
private theorem quad_identity {F H : L[X]} (df : F.natDegree ≤ 1) (dh : H.natDegree ≤ 2)
    (x y z w : L) :
    let U := fun t => F.eval t - F.eval x
    let V := fun t => H.eval t - H.eval x
    V w * U y * U z * (U z - U y) =
      V y * U w * U z * (U z - U w) + V z * U w * U y * (U w - U y) := by
  have f (t : L) : F.eval t - F.eval x = F.coeff 1 * (t-x) := by
    simp only [eval_eq_sum_range' (show F.natDegree < 2 by omega),Finset.sum_range_succ,
      Finset.sum_range_zero]; ring
  have h (t : L) : H.eval t - H.eval x =
      (H.coeff 1 + H.coeff 2 * (t+x)) * (t-x) := by
    simp only [eval_eq_sum_range' (show H.natDegree < 3 by omega),Finset.sum_range_succ,
      Finset.sum_range_zero]; ring
  simp only [f,h]
  ring

theorem curve_interpolate_quadratic {F H : L[X]} (df : F.natDegree ≤ 1) (dh : H.natDegree ≤ 2)
    (t : Fin 7 → L) (b : Fin 7 → ZMod 7)
    (fg : ∀ a, PrimeResidue (F.eval (t a)) a.val)
    (fh : ∀ a, PrimeResidue (H.eval (t a)) (b a)) :
    ∃ v q : ZMod 7, ∀ a : Fin 7, b a = b 0 + v*a.val + q*(a.val:ZMod 7)^2 := by
  let B := b 1 - b 0
  let D := b 2 - b 0
  refine ⟨(4*B-D)/2,(D-2*B)/2,?_⟩
  intro a
  have gx (j : Fin 7) : PrimeResidue (F.eval (t j) - F.eval (t 0)) j.val := by
    simpa using (fg j).sub (fg 0)
  have hx (j : Fin 7) := (fh j).sub (fh 0)
  have left := (((hx a).mul (gx 1)).mul (gx 2)).mul ((gx 2).sub (gx 1))
  have right := ((((hx 1).mul (gx a)).mul (gx 2)).mul ((gx 2).sub (gx a))).add
    ((((hx 2).mul (gx a)).mul (gx 1)).mul ((gx a).sub (gx 1)))
  have eq := quad_identity df dh (t 0) (t 1) (t 2) (t a)
  dsimp only at eq
  rw [eq] at left
  have res := left.unique right
  change (b a-b 0)*1*2*(2-1) =
    (b 1-b 0)*a.val*2*(2-a.val) + (b 2-b 0)*a.val*1*(a.val-1) at res
  have nz : (2:ZMod 7) ≠ 0 := by decide
  dsimp [B,D]
  field_simp
  linear_combination res

/-- On at least one disk the label is a quadratic polynomial over the
prime field. No condition on the coefficients of the two inputs is added. -/
theorem curve_quadratic_disk {u : L} (pu : IsPrimitiveRoot u 7) {g h : ℚ[X]}
    (small : h.natDegree < 18)
    {R : ℝ} {t : Fin 7 → Fin 6 → L} (pos : 0 < R)
    (sep : ∀ i j, i ≠ j → R < ‖t 0 i - t 0 j‖)
    (gt : ∀ a i, aeval (t a i) g = u^a.val)
    (near : ∀ a i, ‖t a i - t 0 i‖ ≤ R)
    (roots : (g.map (algebraMap ℚ L) - C (1:L)).roots = Finset.univ.val.map (t 0))
    (b : Fin 7 → Fin 6 → Fin 7) (lab : ∀ a i, aeval (t a i) h = u^(b a i).val) :
    ∃ (i : Fin 6) (v q : ZMod 7), ∀ a : Fin 7,
      ((b a i).val : ZMod 7) = (b 0 i).val + v*a.val + q*(a.val:ZMod 7)^2 := by
  let P := g.map (algebraMap ℚ L) - C (1:L)
  let S := h.map (algebraMap ℚ L) - C (1:L)
  have d : S.natDegree < 18 := by unfold S; rw [natDegree_sub_C,natDegree_map]; exact small
  obtain ⟨i,hi⟩ := curve_sparse_disk sep d
  obtain ⟨F,df,hf⟩ := curve_normalized_approx (P := P) pu (c := t 0 i) (R := R)
  obtain ⟨H,dh,hh⟩ := curve_normalized_approx (P := S) pu (c := t 0 i) (R := R)
  unfold P at df
  rw [roots,curve_one_inside pos sep i] at df
  refine ⟨i,curve_interpolate_quadratic df (dh.trans hi) (fun a => t a i)
    (fun a => (b a i).val) ?_ ?_⟩
  · intro a
    exact hf _ (near a i) a.val (by simp only [P,eval_sub,eval_map_algebraMap,gt,eval_C])
  · intro a
    exact hh _ (near a i) (b a i).val (by simp only [S,eval_sub,eval_map_algebraMap,lab,eval_C])

end
end A066023.Parametric
