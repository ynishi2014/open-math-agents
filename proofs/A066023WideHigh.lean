import A066023WideBranch

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u w x : L}

theorem WideData.high_count (D : WideData g h u) (pu : IsPrimitiveRoot w 7)
    (gx : aeval x g = w) {j : ℕ} (lo : 3 ≤ j) (hi : j < 7) (hx : aeval x h = w^j) :
    (g.map (algebraMap ℚ L)-C w).roots.count x = 1 := by
  let K := algebraicClosure ℚ L
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ L
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have nz : g^7-1 ≠ 0 := by
    intro e
    have d := congrArg natDegree e
    rw [←C_1,natDegree_sub_C,natDegree_pow,natDegree_zero] at d
    have := D.lo
    omega
  have tk (t) (gt : aeval t g = w) : t ∈ K := mem_algebraicClosure_iff.mpr
    ⟨g^7-1,nz,by rw [map_sub,map_pow,gt,pu.pow_eq_one,map_one,sub_self]⟩
  let U : K := ⟨w,mem_algebraicClosure_iff.mpr
    (show IsIntegral ℚ w from (pu.isIntegral (by decide)).tower_top).isAlgebraic⟩
  have pz : IsPrimitiveRoot (f U) 7 := by
    apply primitive_seven
    · rw [←map_pow,←map_one f]
      apply congrArg f
      apply K.val.injective
      rw [map_pow,map_one]; exact pu.pow_eq_one
    · intro e
      have ev := congrArg K.val (f.injective (e.trans (map_one f).symm))
      rw [map_one] at ev
      exact pu.ne_one (by decide) ev
  obtain ⟨_,high⟩ := curve_cyclotomic_points (by have := D.lo; omega) (by have := D.hi; omega)
    D.dh.le D.dv D.bad pz
  obtain ⟨z,_,_,_,cnt,uniq⟩ := high j lo hi
  have same (t : K) (gt : aeval (K.val t) g = w) (ht : aeval (K.val t) h = w^j) : f t = z := by
    apply uniq
    · rw [aeval_algHom_apply]
      apply congrArg f
      exact Subtype.ext ((aeval_algHom_apply K.val t g).symm.trans gt)
    · rw [aeval_algHom_apply,←map_pow]
      apply congrArg f
      exact Subtype.ext ((aeval_algHom_apply K.val t h).symm.trans (ht.trans (map_pow K.val U _).symm))
  let X0 : K := ⟨x,tk x gx⟩
  let P := g.map (algebraMap ℚ K)-C U
  have e1 := eq_rootMultiplicity_map (p := P) (f := K.val.toRingHom) K.val.injective X0
  have e2 := eq_rootMultiplicity_map (p := P) (f := f.toRingHom) f.injective X0
  have m1 : K.val.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ L :=
    RingHom.ext (fun q => K.val.commutes q)
  have m2 : f.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ :=
    RingHom.ext (fun q => f.commutes q)
  unfold P at e1 e2
  rw [Polynomial.map_sub,Polynomial.map_map,m1,Polynomial.map_C] at e1
  rw [Polynomial.map_sub,Polynomial.map_map,m2,Polynomial.map_C,show f.toRingHom X0 = z from
    same X0 gx hx] at e2
  rw [fiber,count_roots] at cnt
  rw [count_roots]
  exact e1.symm.trans (e2.trans cnt)

theorem wide_filter_bounded {S : Multiset L} (T : Multiset L) (p : L → Prop) [DecidablePred p]
    (cover : ∀ x ∈ S, p x → x ∈ T) (single : ∀ x ∈ S, p x → S.count x ≤ 1) :
    (S.filter p).card ≤ T.card := by
  apply Multiset.card_le_card
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases m : x ∈ S.filter p
  · obtain ⟨a,b⟩ := Multiset.mem_filter.mp m
    exact ((Multiset.le_iff_count.mp (Multiset.filter_le p S) x).trans (single x a b)).trans
      (Multiset.count_pos.mpr (cover x a b))
  · rw [Multiset.count_eq_zero.mpr m]; exact Nat.zero_le _

theorem WideData.foreign {p : L → Prop} [DecidablePred p] (D : WideData g h u)
    (many : 4 ≤ ((g.map (algebraMap ℚ L)-C u).roots.filter p).card) :
    ∃ (j : ℕ) (x : L), j ≤ 3 ∧ p x ∧ aeval x g = u ∧ aeval x h = u^j := by
  by_contra! no
  let S := (g.map (algebraMap ℚ L)-C u).roots
  have gx (x) (m : x ∈ S) : aeval x g = u := by
    have e := (mem_roots'.mp m).2
    rwa [IsRoot,eval_sub,eval_map_algebraMap,eval_C,sub_eq_zero] at e
  have lab (x) (m : x ∈ S) (px : p x) : ∃ j : Fin 3, aeval x h = u^(j.val+4) := by
    obtain ⟨T,e⟩ := D.dv
    have eq := congrArg (aeval x) e
    rw [map_sub,map_pow,map_one,map_mul,map_sub,map_pow,gx x m,D.pu.pow_eq_one,map_one,
      sub_self,zero_mul] at eq
    obtain ⟨j,hj,he⟩ := D.pu.eq_pow_of_pow_eq_one (sub_eq_zero.mp eq)
    have big : 3 < j := lt_of_not_ge fun sm => no j x sm px (gx x m) he.symm
    exact ⟨⟨j-4,by omega⟩,by simp only [Nat.sub_add_cancel big]; exact he.symm⟩
  obtain ⟨a,_,ha⟩ := D.high u D.pu
  let f (j : Fin 3) := a j.succ
  have cov (x) (m : x ∈ S) (px : p x) : x ∈ Finset.univ.val.map f := by
    obtain ⟨j,hj⟩ := lab x m px
    exact Multiset.mem_map.mpr ⟨j,Finset.mem_val.mpr (Finset.mem_univ _),
      D.high_same D.pu (ha j.succ).2.1 (gx x m) (j := j.val+4) (by omega) (by omega)
        (ha j.succ).2.2 hj⟩
  have single (x) (m : x ∈ S) (px : p x) : S.count x ≤ 1 := by
    obtain ⟨j,hj⟩ := lab x m px
    exact (D.high_count D.pu (gx x m) (by omega) (by omega) hj).le
  have le := many.trans (wide_filter_bounded _ p cov single)
  simp at le


end
end A066023.Parametric
