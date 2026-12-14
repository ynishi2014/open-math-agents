import A066023CurveLocalInput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField

variable {g h : ℚ[X]} {u : L}
variable {D : SixGrid g h u} {W : L[X]} (B : CurveCluster D W)

private theorem root_budget {S : Finset (Fin 6)} {z : Fin 6 → ZMod 7}
    (inj : Set.InjOn z S) {Q : CurveResidue[X]} (ne : Q ≠ 0)
    (div : ∀ i ∈ S, X^7-C (algebraMap (ZMod 7) CurveResidue (z i)) ∣ Q) :
    S.card*7 ≤ Q.natDegree := by
  let f (i : Fin 6) := X-C (algebraMap (ZMod 7) CurveResidue (z i))
  have eq (i) : f i ^ 7 = X^7-C (algebraMap (ZMod 7) CurveResidue (z i)) := by
    unfold f
    rw [sub_pow_char,←map_pow,←map_pow,ZMod.pow_card]
  have d : ∏ i ∈ S, (f i)^7 ∣ Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj neq
      have diff : algebraMap (ZMod 7) CurveResidue (z i) ≠
          algebraMap (ZMod 7) CurveResidue (z j) :=
        fun e => neq (inj hi hj ((algebraMap (ZMod 7) CurveResidue).injective e))
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr diff).isUnit).pow
    · intro i hi
      rw [eq]; exact div i hi
  have le := natDegree_le_of_dvd d ne
  rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)] at le
  simpa [f,natDegree_pow] using le

theorem CurveCluster.input_reductions (pu : IsPrimitiveRoot u 7) {μ : CurveO}
    (he : ∀ i (hi : i ∈ B.group) (a : Fin 7),
      curveIn ((B.product+C μ).eval (B.point hi a)) = curveIn μ * u^a.val) :
    ∃ z : Fin 6 → ZMod 7, Set.InjOn z B.group ∧ ∀ i (hi : i ∈ B.group),
      (localFactor (B.point hi)).map curveRed =
        X^7-C (algebraMap (ZMod 7) CurveResidue (z i)) ∧
      (localFactor (B.point hi)).map curveMod =
        X^7-C (algebraMap (ZMod 7) CurveModSeven (z i)) := by
  obtain ⟨z,inj,spec⟩ := B.residue_indices pu
  refine ⟨z,inj,?_⟩
  intro i hi
  obtain ⟨fine,coarse⟩ := spec i hi
  rw [B.pure_factor he pu curveRed hi,B.pure_factor he pu curveMod hi,
    coarse,←map_pow,ZMod.pow_card,fine]
  exact ⟨rfl,rfl⟩

/-- If the output needed a larger normalization, its nonzero reduction
would have at least seven zeros per center, counted with multiplicity. -/
theorem CurveCluster.output_bound (pu : IsPrimitiveRoot u 7)
    {P Q : CurveO[X]} {y : L} {z : Fin 6 → ZMod 7}
    (inj : Set.InjOn z B.group)
    (fact : ∀ i (hi : i ∈ B.group), (localFactor (B.point hi)).map curveRed =
      X^7-C (algebraMap (ZMod 7) CurveResidue (z i)))
    (nz : Q.map curveRed ≠ 0) (deg : 6*(Q.map curveRed).natDegree ≤ 17*B.group.card)
    (value : ∀ i (hi : i ∈ B.group) a,
      y * curveIn (Q.eval (B.point hi a)) =
        curveIn (curveKappa pu i) * curveIn (P.eval (B.point hi a))^D.v) :
    ‖y‖ ≤ 1 := by
  by_contra! large
  have lt : ‖y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ large
  let w := curveInt _ lt.le
  have vanish := (curveRed_zero w).mpr lt
  have ne : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have d (i) (hi : i ∈ B.group) :
      X^7-C (algebraMap (ZMod 7) CurveResidue (z i)) ∣ Q.map curveRed := by
    have hval (a) : Q.eval (B.point hi a) =
        (w*curveKappa pu i)*(P.eval (B.point hi a))^D.v := by
      apply curveIn_inj
      rw [map_mul,map_mul,map_pow,show curveIn w = y⁻¹ from rfl,mul_assoc,
        ←value i hi a,inv_mul_cancel_left₀ ne]
    have hd := curve_local_output curveRed (B.point_injective hi) (fact i hi) hval
    simpa only [map_mul,vanish,zero_mul,C_0,sub_zero] using hd
  have low := root_budget inj nz d
  have : 2 ≤ B.group.card := B.size
  omega

theorem CurveCluster.output_normal (pu : IsPrimitiveRoot u 7)
    {P Q : CurveO[X]} {y : L} {z : Fin 6 → ZMod 7}
    (inj : Set.InjOn z B.group)
    (fact : ∀ i (hi : i ∈ B.group), (localFactor (B.point hi)).map curveRed =
        X^7-C (algebraMap (ZMod 7) CurveResidue (z i)) ∧
      (localFactor (B.point hi)).map curveMod =
        X^7-C (algebraMap (ZMod 7) CurveModSeven (z i)))
    (nz : Q.map curveRed ≠ 0)
    (deg : 6*(Q.map curveRed).natDegree ≤ 17*B.group.card)
    (fine : 6*(Q.map curveMod).natDegree ≤ 17*B.group.card + 30)
    (top : (Q.map curveMod).natDegree ≤ 17)
    (value : ∀ i (hi : i ∈ B.group) a,
      y * curveIn (Q.eval (B.point hi a)) =
        curveIn (curveKappa pu i) * curveIn (P.eval (B.point hi a))^D.v)
    (dp : (P.map curveRed).natDegree = B.group.card)
    (mono : B.group = Finset.univ → (P.map curveMod).Monic ∧ (P.map curveMod).natDegree = 6) :
    False := by
  have bound := B.output_bound pu inj (fun i hi => (fact i hi).1) nz deg value
  let V := C (curveInt y bound) * Q
  have le {T : Type} [CommRing T] (ρ : CurveO →+* T) :
      (V.map ρ).natDegree ≤ (Q.map ρ).natDegree := by
    unfold V
    rw [Polynomial.map_mul,Polynomial.map_C]
    exact natDegree_C_mul_le ..
  have hval (i) (hi : i ∈ B.group) (a) :
      V.eval (B.point hi a) = curveKappa pu i * (P.eval (B.point hi a))^D.v := by
    apply curveIn_inj
    unfold V
    rw [eval_mul,eval_C,map_mul,map_mul,map_pow,curveInt_val,value]
  have size := curve_group_size pu D B.main B.size
  apply curve_interpolation_contradiction pu size D.low dp mono
    ((Nat.mul_le_mul_left 6 (le curveRed)).trans deg)
    ((Nat.mul_le_mul_left 6 (le curveMod)).trans fine) ((le curveMod).trans top) inj
  · exact fun i hi => curve_local_output curveRed (B.point_injective hi)
      (fact i hi).1 (hval i hi)
  · exact fun i hi => curve_local_output curveMod (B.point_injective hi)
      (fact i hi).2 (hval i hi)

end
end A066023.Parametric
