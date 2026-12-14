import A066023SevenInput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "J" => Option (Fin 6)
variable {g h : ℚ[X]} {u : L}
variable {D : SevenGrid g h u} (B : SevenCluster D)

theorem seven_root_budget {S : Finset (J)} {z : J → ZMod 7}
    (inj : Set.InjOn z S) {Q : CurveResidue[X]} (ne : Q ≠ 0)
    (div : ∀ i ∈ S, X^7-C (algebraMap (ZMod 7) CurveResidue (z i)) ∣ Q) :
    S.card*7 ≤ Q.natDegree := by
  let f (i : J) := X-C (algebraMap (ZMod 7) CurveResidue (z i))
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

theorem SevenCluster.input_reductions (pu : IsPrimitiveRoot u 7) {μ : CurveO}
    (he : ∀ i (hi : i ∈ B.group) (a : Fin 7),
      curveIn ((B.product+C μ).eval (B.point hi a)) = curveIn μ * u^a.val) :
    ∃ z : J → ZMod 7, Set.InjOn z B.group ∧ ∀ i (hi : i ∈ B.group),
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
theorem SevenCluster.output_bound {T : Finset J} (sub : T ⊆ B.group) {κ : J → CurveO} {v : ℕ}
    {P Q : CurveO[X]} {y : L} {z : J → ZMod 7}
    (inj : Set.InjOn z B.group)
    (fact : ∀ i (hi : i ∈ B.group), (localFactor (B.point hi)).map curveRed =
      X^7-C (algebraMap (ZMod 7) CurveResidue (z i)))
    (nz : Q.map curveRed ≠ 0) (deg : (Q.map curveRed).natDegree < T.card*7)
    (value : ∀ i (ht : i ∈ T) a,
      y * curveIn (Q.eval (B.point (sub ht) a)) =
        curveIn (κ i) * curveIn (P.eval (B.point (sub ht) a))^v) :
    ‖y‖ ≤ 1 := by
  by_contra! large
  have lt : ‖y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ large
  let w := curveInt _ lt.le
  have vanish := (curveRed_zero w).mpr lt
  have ne : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have d (i) (ht : i ∈ T) :
      X^7-C (algebraMap (ZMod 7) CurveResidue (z i)) ∣ Q.map curveRed := by
    have hi := sub ht
    have hval (a) : Q.eval (B.point hi a) =
        (w*κ i)*(P.eval (B.point hi a))^v := by
      apply curveIn_inj
      rw [map_mul,map_mul,map_pow,show curveIn w = y⁻¹ from rfl,mul_assoc,
        ←value i ht a,inv_mul_cancel_left₀ ne]
    have hd := curve_local_output curveRed (B.point_injective hi) (fact i hi) hval
    simpa only [map_mul,vanish,zero_mul,C_0,sub_zero] using hd
  exact deg.not_ge (seven_root_budget (inj.mono (show (↑T : Set J) ⊆ ↑B.group from sub)) nz d)

theorem SevenCluster.output_rep (pu : IsPrimitiveRoot u 7) (W : L[X]) (v : ℕ)
    (κ : J → CurveO) {T : Finset J} (sub : T ⊆ B.group)
    (out : ∀ i ∈ T, ∀ a, W.eval (D.t a i) = curveIn (κ i) * (u^a.val)^v)
    (small : (enlargedRoots W.roots B.origin ‖B.scale‖ ‖u-1‖).card < T.card*7) :
    ∃ (μ : CurveO) (V : CurveO[X]) (z : J → F),
      Set.InjOn z B.group ∧
      V.natDegree ≤ W.natDegree ∧
      coeffGrowth V (enlargedRoots W.roots B.origin ‖B.scale‖ ‖u-1‖).card ‖u-1‖ ∧
      (∀ i (hi : i ∈ T), V.eval ∘ B.point (sub hi) =
        fun a => κ i * ((B.product+C μ).eval (B.point (sub hi) a))^v) ∧
      (∀ i (hi : i ∈ B.group), (localFactor (B.point hi)).map curveRed =
        X^7-C (algebraMap F CurveResidue (z i)) ∧
        (localFactor (B.point hi)).map curveMod =
        X^7-C (algebraMap F CurveModSeven (z i))) ∧
      (∀ i (hi : i ∈ B.group), curveRed (B.point hi 0) = algebraMap F CurveResidue (z i)) := by
  obtain ⟨μ,_,he⟩ := B.input_unit pu
  obtain ⟨z,inj,spec⟩ := B.residue_indices pu
  have fact (i) (hi : i ∈ B.group) :
      (localFactor (B.point hi)).map curveRed = X^7-C (algebraMap F CurveResidue (z i)) ∧
      (localFactor (B.point hi)).map curveMod = X^7-C (algebraMap F CurveModSeven (z i)) := by
    obtain ⟨fine,coarse⟩ := spec i hi
    rw [B.pure_factor he pu curveRed hi,B.pure_factor he pu curveMod hi,
      coarse,←map_pow,ZMod.pow_card,fine]
    exact ⟨rfl,rfl⟩
  obtain ⟨Q,d,qe,nz,dq,grow⟩ :=
    curve_growth_prod pu B.origin B.scale B.scale_ne W.roots
  have dr := (curve_growth_degrees pu grow).1
  let y := (W.leadingCoeff * d) * (curveIn μ)^v
  have compare (i) (hi : i ∈ T) (a) :
      y * curveIn (Q.eval (B.point (sub hi) a)) = curveIn (κ i) *
        curveIn ((B.product+C μ).eval (B.point (sub hi) a))^v := by
    have e := (IsAlgClosed.splits W).eval_eq_prod_roots
      (B.origin+B.scale*curveIn (B.point (sub hi) a))
    rw [qe,B.point_eval,out i hi] at e
    rw [he,mul_pow]
    unfold y
    linear_combination -(curveIn μ)^v * e
  have bound := B.output_bound sub inj (fun i hi => (fact i hi).1) nz (dr.trans_lt small) compare
  let V := C (curveInt y bound) * Q
  refine ⟨μ,V,z,inj,(natDegree_C_mul_le ..).trans (dq.trans (card_roots' _)),?_,?_,fact,
    fun i hi => (spec i hi).2⟩
  · intro j
    unfold V; rw [coeff_C_mul,map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) bound).trans (grow j)
  · intro i hi
    funext a
    apply curveIn_inj
    unfold V
    rw [Function.comp_apply,eval_mul,eval_C,map_mul,map_mul,map_pow,curveInt_val,compare i hi a]

end
end A066023.Parametric
