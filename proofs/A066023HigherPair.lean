import A066023HigherExternal

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

theorem HigherGrid.bad (D : HigherGrid g h u) : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3) := by
  rintro (e|e|e|e)
  · exact D.diff_ne 0 (by rw [pow_zero,e,sub_self])
  · exact D.diff_ne 1 (by rw [pow_one,e,sub_self])
  · exact D.diff_ne 2 (by rw [e,sub_self])
  · exact D.diff_ne 3 (by rw [e,sub_self])

theorem HigherGrid.high_same (D : HigherGrid g h u) {x y : L}
    (gx : aeval x g = u) (gy : aeval y g = u)
    {j : ℕ} (lo : 3 ≤ j) (hi : j < 7)
    (hx : aeval x h = u^j) (hy : aeval y h = u^j) : x = y := by
  let K := algebraicClosure ℚ L
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ L
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have nz : g^7-1 ≠ 0 := by
    intro e
    have d := congrArg natDegree e
    rw [←C_1,natDegree_sub_C,natDegree_pow,natDegree_zero] at d
    have := D.lo
    omega
  have tk (t) (gt : aeval t g = u) : t ∈ K := mem_algebraicClosure_iff.mpr
    ⟨g^7-1,nz,by rw [map_sub,map_pow,gt,D.pu.pow_eq_one,map_one,sub_self]⟩
  let U : K := ⟨u,mem_algebraicClosure_iff.mpr
    (show IsIntegral ℚ u from (D.pu.isIntegral (by decide)).tower_top).isAlgebraic⟩
  have pz : IsPrimitiveRoot (f U) 7 := by
    apply primitive_seven
    · rw [←map_pow,←map_one f]
      apply congrArg f
      apply K.val.injective
      rw [map_pow,map_one]; exact D.pu.pow_eq_one
    · intro e
      have ev := congrArg K.val (f.injective (e.trans (map_one f).symm))
      rw [map_one] at ev
      exact D.pu.ne_one (by decide) ev
  obtain ⟨_,high⟩ := curve_cyclotomic_points (by have := D.lo; omega) (by have := D.hi; omega)
    D.dh.le D.dv D.bad pz
  obtain ⟨z,_,_,_,_,uniq⟩ := high j lo hi
  have same (t : K) (gt : aeval (K.val t) g = u) (ht : aeval (K.val t) h = u^j) : f t = z := by
    apply uniq
    · rw [aeval_algHom_apply]
      apply congrArg f
      exact Subtype.ext ((aeval_algHom_apply K.val t g).symm.trans gt)
    · rw [aeval_algHom_apply,←map_pow]
      apply congrArg f
      exact Subtype.ext ((aeval_algHom_apply K.val t h).symm.trans (ht.trans (map_pow K.val U _).symm))
  exact congrArg K.val (f.injective ((same ⟨x,tk _ gx⟩ gx hx).trans
    (same ⟨y,tk _ gy⟩ gy hy).symm))

theorem HigherCluster.external_low (zero : D.v = 0) (pair : B.group.card = 2) (kz : B.k = 0) :
    ∃ (x : L) (q : ℕ), q ≤ 2 ∧ aeval x g = u ∧ B.far x ∧ aeval x h = u^q := by
  obtain ⟨x,gx,far⟩ := B.external zero pair kz
  obtain ⟨T,hT⟩ := D.dv
  have e := congrArg (aeval x) hT
  rw [map_sub,map_pow,map_one,map_mul,map_sub,map_pow,gx,D.pu.pow_eq_one,map_one,sub_self,
    zero_mul] at e
  obtain ⟨q,hq,hx⟩ := D.pu.eq_pow_of_pow_eq_one (sub_eq_zero.mp e)
  refine ⟨x,q,?_,gx,far,hx.symm⟩
  by_contra! high
  let i : Fin 6 := ⟨q-1,by omega⟩
  have j : i.val+1 = q := Nat.sub_add_cancel (by omega)
  have gt : aeval (D.t 1 i) g = u := by simp [D.gt]
  have ht : aeval (D.t 1 i) h = u^q := by rw [D.ht,zero,pow_zero,mul_one,j]
  have eq := D.high_same gx gt high hq hx.symm ht
  have ext := far i
  rw [eq] at ext
  exact ext.not_gt ((D.nearC 1 i).trans_lt (B.large.trans B.outer_large))

theorem HigherCluster.no_empty_pair (zero : D.v = 0) (pair : B.group.card = 2) (kz : B.k = 0) :
    False := by
  obtain ⟨x,q,hq,gx,far,hx⟩ := B.external_low zero pair kz
  have low := B.wide_zero zero pair kz q hq
  obtain ⟨R,eq⟩ := D.extra_div q
  have nz := D.diff_ne q
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr nz
  rw [eq,Polynomial.map_mul] at ne
  rw [eq,Polynomial.map_mul,roots_mul ne,HigherCluster.wide,curveOpen,Multiset.filter_add,
    ←curveOpen,←HigherCluster.wide,B.wide_extra zero pair kz,zero_add] at low
  have total := B.wide_total R
  rw [pair] at total
  have root : aeval x R = 0 := by
    have e := congrArg (aeval x) eq
    rw [map_sub,map_pow,gx,hx,sub_self,map_mul] at e
    apply (mul_eq_zero.mp e.symm).resolve_left
    intro j
    have r := congrArg (aeval x) D.fac
    rw [map_sub,map_one,gx,map_mul,j,mul_zero] at r
    exact D.pu.ne_one (by decide) (sub_eq_zero.mp r)
  rw [eq] at nz
  have ext := B.foreign_six far gx R (right_ne_zero_of_mul nz) root
  have size := congrArg Multiset.card (Multiset.filter_add_not B.far
    (R.map (algebraMap ℚ L)).roots)
  rw [Multiset.card_add,←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at size
  have ub : (h-g^q).natDegree < 3*g.natDegree := by
    apply (natDegree_sub_le ..).trans_lt
    rw [natDegree_pow]
    have := D.lo
    exact max_lt D.dh (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  rw [eq,natDegree_mul D.nz (right_ne_zero_of_mul nz)] at ub
  have := D.degree
  have := D.hi
  unfold HigherCluster.wide curveOpen at total
  omega

theorem HigherCluster.no_pair_eight (pair : B.group.card = 2) (deg : g.natDegree = 8) : False := by
  obtain ⟨kz,zero⟩ := B.pair_eight pair deg
  exact B.no_empty_pair zero pair kz

end
end A066023.Parametric
