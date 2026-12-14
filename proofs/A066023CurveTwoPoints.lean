import A066023CurveExpansion

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u c l : L} {g h : ℚ[X]} {P : L[X]}

theorem DiskModel.shift_count (M : DiskModel P c l) {t : L} (le : ‖t‖ ≤ ‖M.coeff‖)
    (ln : l ≠ 0) (nz : P-C t ≠ 0) (pos : 0 < (M.poly.map curveRed).natDegree) :
    (insideRoots (P-C t).roots c ‖l‖).card = (M.poly.map curveRed).natDegree := by
  have sm : ‖t/M.coeff‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr M.nonzero),one_mul]; exact le
  let d := curveInt _ sm
  let Q := M.poly-C d
  have qr : (Q.map curveRed).natDegree = (M.poly.map curveRed).natDegree := by
    unfold Q; rw [Polynomial.map_sub,Polynomial.map_C,natDegree_sub_C]
  have eq : curveScale (P-C t) c l = C M.coeff * Q.map curveIn := by
    unfold Q
    rw [curve_scale_sub,M.scaled,Polynomial.map_sub,Polynomial.map_C,mul_sub,←map_mul,
      show curveIn d = _ from curveInt_val _ _,mul_div_cancel₀ _ M.nonzero]
  obtain ⟨N⟩ := disk_models nz c l ln
  have e := N.counts M.nonzero (show Q.map curveRed ≠ 0 by
    intro z; rw [z,natDegree_zero] at qr; exact pos.ne qr) eq
  exact e.1.symm.trans qr

variable {D : HigherData g h u} {i : Fin 6}

theorem HigherData.two_points (M : DiskModel D.basePoly (D.c i) l)
    (size : ‖M.coeff‖ = ‖u-1‖) (ln : l ≠ 0) (lm : l ∈ ℚ⟮u⟯)
    (deg : (M.poly.map curveRed).natDegree = 7) (a : Fin 6) :
    ∃ x y : CurveO, x ≠ y ∧ curveIn x ∈ ℚ⟮u⟯ ∧ curveIn y ∈ ℚ⟮u⟯ ∧
      aeval (D.c i+l*curveIn x) g = u^(a.val+1) ∧
      aeval (D.c i+l*curveIn y) g = u^(a.val+1) := by
  let v := u^(a.val+1)
  have pv : IsPrimitiveRoot v 7 := curve_primitive_pow D.pu a
  have inc : ℚ⟮v⟯ ≤ ℚ⟮u⟯ := IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) _)
  obtain ⟨b,inj,hb⟩ := D.high v pv
  let S := D.basePoly-C (v-1)
  have nz : S ≠ 0 := D.shift_ne _
  have count : (insideRoots S.roots (D.c i) ‖l‖).card = 7 :=
    (M.shift_count (by rw [size,curve_pi_eq D.pu pv]) ln nz (by omega)).trans deg
  have dv : ∏ j, (X-C (b j)) ∣ S := by
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
    intro j
    apply dvd_iff_isRoot.mpr
    unfold S HigherData.basePoly
    rw [IsRoot,eval_sub,eval_sub,eval_map_algebraMap,(hb j).2.1,eval_one,eval_C,sub_self]
  have le : Finset.univ.val.map b ≤ S.roots := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots nz _).mp
    rw [Multiset.map_map]; exact dv
  let T := Finset.univ.filter (fun j => ‖b j-D.c i‖ ≤ ‖l‖)
  have lb : 1 < T.card := by
    let R := S.roots - Finset.univ.val.map b
    have rem : R.card + 4 = S.roots.card := by
      have e := congrArg Multiset.card (Multiset.sub_add_cancel le)
      rw [Multiset.card_add,Multiset.card_map] at e
      exact e
    have ds : S.roots.card ≤ 9 := by
      apply (card_roots' S).trans
      unfold S HigherData.basePoly
      rw [natDegree_sub_C,←C_1,natDegree_sub_C,natDegree_map]
      exact D.hi
    have rr : (insideRoots R (D.c i) ‖l‖).card ≤ R.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    have id : R + Finset.univ.val.map b = S.roots := Multiset.sub_add_cancel le
    rw [←id,insideRoots,Multiset.filter_add,Multiset.card_add,Multiset.filter_map,
      Multiset.card_map] at count
    change (insideRoots R (D.c i) ‖l‖).card + T.card = 7 at count
    omega
  obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp lb
  have lift (w) (hw : w ∈ T) :
      ∃ z : CurveO, curveIn z ∈ ℚ⟮u⟯ ∧ D.c i+l*curveIn z = b w := by
    have le : ‖(b w-D.c i)/l‖ ≤ 1 := by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr ln),one_mul]; exact (Finset.mem_filter.mp hw).2
    refine ⟨curveInt _ le,div_mem (sub_mem (inc (hb w).1) (curve_centers_mem _ _ _)) lm,?_⟩
    rw [curveInt_val,mul_div_cancel₀ _ ln,add_sub_cancel]
  obtain ⟨x,mx,ex⟩ := lift j hj
  obtain ⟨y,my,ey⟩ := lift k hk
  exact ⟨x,y,fun h => ne (inj (by rw [←ex,←ey,h])),mx,my,by rw [ex]; exact (hb j).2.1,
    by rw [ey]; exact (hb k).2.1⟩

end
end A066023.Parametric
