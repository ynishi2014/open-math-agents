import A066023CurveDiskFibers

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

theorem curve_root_sum {K : Type*} [Field K] {I : Type} [Fintype I]
    (f : I → K) (inj : Function.Injective f) (Q : K[X]) :
    ∑ i, rootMultiplicity (f i) Q ≤ Q.natDegree := by
  let T := Finset.univ.image f
  have equal : ∑ i, rootMultiplicity (f i) Q = ∑ x ∈ T, Q.roots.count x := by
    unfold T
    rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
    simp only [count_roots]
  rw [equal]
  let U := T ∪ Q.roots.toFinset
  have le := Finset.sum_le_sum_of_subset (show T ⊆ U from Finset.subset_union_left)
    (f := fun x => Q.roots.count x)
  rw [Multiset.sum_count_eq_card (fun x h => Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr h))] at le
  exact le.trans (card_roots' Q)

theorem curve_derivative_sum {P : CurveResidue[X]} (pos : 0 < P.natDegree)
    (nz : derivative P ≠ 0) {w : CurveResidue} (nw : w ≠ 0) :
    ∑ a : Fin 7, rootMultiplicity (a.val : CurveResidue) (P^7+C w*P) ≤ P.natDegree + 6 := by
  let Q := P^7+C w*P
  have e : derivative Q = C w * derivative P := by
    unfold Q
    rw [derivative_add,derivative_pow,CharP.cast_eq_zero CurveResidue 7,C_0,zero_mul,
      zero_mul,zero_add,derivative_mul,derivative_C,zero_mul,zero_add]
  have nd : derivative Q ≠ 0 := by rw [e]; exact mul_ne_zero (C_ne_zero.mpr nw) nz
  have inj : Function.Injective (fun a : Fin 7 => (a.val : CurveResidue)) := by
    intro a b h
    have eq : (a.val:F) = b.val := (algebraMap F CurveResidue).injective (by simpa using h)
    exact (by decide : ∀ a b : Fin 7, (a.val:F) = b.val → a = b) a b eq
  have le (a : Fin 7) : rootMultiplicity (a.val:CurveResidue) Q ≤
      rootMultiplicity (a.val:CurveResidue) (derivative Q) + 1 := by
    have := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Q (a.val:CurveResidue) nd
    omega
  apply (Finset.sum_le_sum (fun i _ => le i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  have upper := curve_root_sum _ inj (derivative Q)
  have ub : (derivative Q).natDegree < P.natDegree := by
    rw [e]
    exact (natDegree_C_mul_le ..).trans_lt (natDegree_derivative_lt pos.ne')
  omega

theorem curve_cover_prime {c l u : L} (pu : IsPrimitiveRoot u 7)
    (cm : c ∈ ℚ⟮u⟯) (lm : l ∈ ℚ⟮u⟯) (ln : l ≠ 0) (s : Multiset L) :
    (insideRoots s c ‖l‖).card ≤
      (insideRoots (s.filter (fun t => t ∉ ℚ⟮u⟯)) c ‖l‖).card +
      ∑ i : Fin 7, (curveOpen s (c+l*(i.val:L)) ‖l‖).card := by
  induction s using Multiset.induction_on with
  | empty =>
    have eq (i : Fin 7) : (curveOpen 0 (c+l*(i.val:L)) ‖l‖).card = 0 := rfl
    simp [eq,insideRoots]
  | @cons x s ih =>
    have add (i : Fin 7) : (curveOpen (x ::ₘ s) (c+l*(i.val:L)) ‖l‖).card =
        (curveOpen s (c+l*(i.val:L)) ‖l‖).card +
        if ‖x-(c+l*(i.val:L))‖ < ‖l‖ then 1 else 0 := by
      by_cases yes : ‖x-(c+l*(i.val:L))‖ < ‖l‖ <;> simp [yes,curveOpen]
    simp only [add,Finset.sum_add_distrib]
    by_cases inside : ‖x-c‖ ≤ ‖l‖
    · by_cases mem : x ∈ ℚ⟮u⟯
      · have lp := norm_pos_iff.mpr ln
        obtain ⟨a,h⟩ := curve_field_residue pu (div_mem (sub_mem mem cm) lm)
          (by rw [norm_div,div_le_iff₀ lp,one_mul]; exact inside)
        have gt : ‖x-(c+l*(a.val:L))‖ < ‖l‖ := by
          have e := h.trans_lt (curve_pi_small pu)
          rwa [show (x-c)/l-(a.val:L) = (x-(c+l*(a.val:L)))/l by field_simp; ring,
            norm_div,div_lt_iff₀ lp,one_mul] at e
        have lb : 1 ≤ ∑ i : Fin 7, if ‖x-(c+l*(i.val:L))‖ < ‖l‖ then 1 else 0 := by
          have h := Finset.single_le_sum (s := Finset.univ)
            (f := fun i : Fin 7 => if ‖x-(c+l*(i.val:L))‖ < ‖l‖ then 1 else (0:ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          rwa [if_pos gt] at h
        simp only [Finset.sum_boole,Nat.cast_id] at lb
        simp [insideRoots,inside,mem] at ih ⊢
        omega
      · simp [insideRoots,inside,mem] at ih ⊢; omega
    · by_cases mem : x ∈ ℚ⟮u⟯ <;> simp [insideRoots,inside,mem] at ih ⊢ <;> omega

theorem HigherData.disk_foreign {g h : ℚ[X]} {u l : L} {D : HigherData g h u}
    {i : Fin 6} (M : DiskModel D.basePoly (D.c i) l) (size : ‖M.coeff‖ = ‖u-1‖)
    (lm : l ∈ ℚ⟮u⟯) (ln : l ≠ 0)
    (pos : 0 < (M.poly.map curveRed).natDegree) (nz : derivative (M.poly.map curveRed) ≠ 0) :
    6*(M.poly.map curveRed).natDegree ≤ (insideRoots D.other (D.c i) ‖l‖).card + 6 := by
  obtain ⟨w,nw,all,each⟩ := D.disk_fibers M size ln pos
  have cover := curve_cover_prime D.pu (curve_centers_mem D.A i u) lm ln D.allPoly.roots
  have e (a : Fin 7) : (curveOpen D.allPoly.roots (D.c i+l*(a.val:L)) ‖l‖).card =
      rootMultiplicity (a.val : CurveResidue)
        ((M.poly.map curveRed)^7 + C w * (M.poly.map curveRed)) := by
    simpa only [map_natCast] using each a.val
  change (insideRoots D.allPoly.roots (D.c i) ‖l‖).card ≤
    (insideRoots D.other (D.c i) ‖l‖).card +
    ∑ a : Fin 7, (curveOpen D.allPoly.roots (D.c i+l*(a.val:L)) ‖l‖).card at cover
  simp only [e,all] at cover
  have bound := curve_derivative_sum pos nz nw
  omega

end
end A066023.Parametric
