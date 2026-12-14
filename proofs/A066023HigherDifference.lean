import A066023HigherSlope

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

abbrev HigherCluster.wScale (M : B.Model) := M.coeff⁻¹^D.v/(u-1)

theorem HigherCluster.difference (M : B.Model) :
    ∃ V : CurveO[X], B.Rep (h-g^D.v) (B.wScale M) V ∧
      ∀ i (hi : i ∈ B.group) a, V.eval (B.point hi a) =
        curveKappa D.pu i * ((B.input M).eval (B.point hi a))^D.v := by
  have low : (h-g^D.v).natDegree < 42 := by
    apply (natDegree_sub_le ..).trans_lt
    rw [natDegree_pow]
    have := Nat.mul_le_mul_right g.natDegree D.slope_le
    have := D.hi
    have := D.dh
    omega
  exact B.normal M _ _ low (curveKappa D.pu) (by
    intro a i
    rw [map_sub,map_pow,D.ht,D.gt,curveKappa_val,mul_pow,HigherCluster.wScale]; ring)

theorem HigherCluster.w_degree {M : B.Model} {V : CurveO[X]}
    (rep : B.Rep (h-g^D.v) (B.wScale M) V) :
    6*(V.map curveRed).natDegree ≤ 4*6*B.group.card+6*B.k ∧
    6*(V.map curveRed).natDegree ≤ 3*g.natDegree*B.group.card ∧
    V.natDegree ≤ 3*g.natDegree := by
  have d : (h-g^D.v).natDegree ≤ 3*g.natDegree := by
    apply (natDegree_sub_le ..).trans
    rw [natDegree_pow]; exact max_le D.dh.le (Nat.mul_le_mul_right _ D.slope_le)
  have bound : (h-g^D.v).natDegree - D.J.natDegree ≤ 4*6 := by
    have := D.hi; have := D.degree; omega
  refine ⟨(B.budget_extra rep (D.extra_div _)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _),
    (B.budget rep).trans (Nat.mul_le_mul_right _ d),?_⟩
  rw [←natDegree_map_eq_of_injective curveIn_inj V,B.link rep]
  apply (natDegree_C_mul_le ..).trans
  rw [curveScale,natDegree_comp,natDegree_map]
  exact (Nat.mul_le_mul d (show (C B.origin+C B.scale*X).natDegree ≤ 1 by compute_degree)).trans
    (by rw [mul_one])

structure HigherCluster.Output (M : B.Model) where
  V : CurveO[X]
  rep : B.Rep (h-g^D.v) (B.wScale M) V
  z : Fin 6 → F
  inj : Set.InjOn z B.group
  origin : ∀ i (hi : i ∈ B.group), curveRed (B.point hi 0) = algebraMap F CurveResidue (z i)
  values : ∀ i (hi : i ∈ B.group) a, V.eval (B.point hi a) =
    curveKappa D.pu i * ((B.input M).eval (B.point hi a))^D.v
  red : ∀ i ∈ B.group, X^7-C (algebraMap F CurveResidue (z i)) ∣
    V.map curveRed-C (algebraMap F CurveResidue (diskIndex i))*((B.input M).map curveRed)^D.v
  fine : ∀ i ∈ B.group, X^7-C (algebraMap F CurveModSeven (z i)) ∣
    V.map curveMod-C (curveMod (curveKappa D.pu i))*((B.input M).map curveMod)^D.v

theorem HigherCluster.output (M : B.Model) : Nonempty (B.Output M) := by
  obtain ⟨V,rep,ev⟩ := B.difference M
  obtain ⟨z,inj,spec⟩ := B.residue_indices D.pu
  refine ⟨⟨V,rep,z,inj,fun i hi => (spec i hi).2,ev,?_,?_⟩⟩
  · intro i hi
    have e := curve_local_output curveRed (B.point_injective hi)
      (B.pure_factor M curveRed hi) (ev i hi)
    rw [(spec i hi).2,←map_pow,ZMod.pow_card,curveKappa_red] at e
    simpa [diskIndex] using e
  · intro i hi
    have e := curve_local_output curveMod (B.point_injective hi)
      (B.pure_factor M curveMod hi) (ev i hi)
    rw [(spec i hi).1] at e
    exact e

theorem HigherCluster.small_slope {M : B.Model} (A : B.Output M)
    (sm : D.v*(B.group.card+B.k) < 7) :
    D.v*(B.group.card+B.k)+7 ≤ (A.V.map curveRed).natDegree := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp B.two
  have diff : algebraMap F CurveResidue (diskIndex i) ≠ algebraMap F CurveResidue (diskIndex j) :=
    fun e => ne ((by decide : ∀ a b, diskIndex a = diskIndex b → a = b) i j
      ((algebraMap F CurveResidue).injective e))
  have deg := curve_pair_bound (pow_ne_zero D.v (B.input_ne M))
    (by rw [natDegree_pow,B.input_degree]; exact sm) diff (A.red i hi) (A.red j hj)
  rwa [natDegree_pow,B.input_degree] at deg

end
end A066023.Parametric
