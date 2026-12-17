import A066023WideInput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7



variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)

/-- An integral normalization of a rational polynomial in the local coordinate. -/
def WideCluster.Rep (W : ℚ[X]) (m : L) (V : CurveO[X]) :=
  ∀ x : CurveO, curveIn (V.eval x) = m * aeval (B.origin+B.scale*curveIn x) W

theorem WideCluster.link {W : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep W m V) :
    V.map curveIn = C m * curveScale (W.map (algebraMap ℚ L)) B.origin B.scale := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => (n:L)) Nat.cast_injective).mono
  rintro _ ⟨n,rfl⟩
  change eval (n:L) _ = eval (n:L) _
  rw [←map_natCast curveIn,eval_map,eval₂_at_apply,rep,eval_mul,eval_C,curveScale,
    eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,eval_map_algebraMap]

theorem WideCluster.red_count {W : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep W m V) (nz : V.map curveRed ≠ 0) :
    W ≠ 0 ∧ (V.map curveRed).natDegree =
      (insideRoots (W.map (algebraMap ℚ L)).roots B.origin ‖B.scale‖).card := by
  have link := B.link rep
  have ne : V.map curveIn ≠ 0 :=
    (Polynomial.map_ne_zero_iff curveIn_inj).mpr (fun e => nz (by rw [e,Polynomial.map_zero]))
  rw [link] at ne
  have mn : m ≠ 0 := by intro e; rw [e,C_0,zero_mul] at ne; contradiction
  have wn : W ≠ 0 := by
    intro e; rw [e,Polynomial.map_zero,curveScale,zero_comp,mul_zero] at ne; contradiction
  obtain ⟨M⟩ := disk_models ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr wn)
    B.origin B.scale B.scale_ne
  refine ⟨wn,(M.counts (inv_ne_zero mn) nz ?_).1⟩
  rw [link,←mul_assoc,←map_mul,inv_mul_cancel₀ mn,C_1,one_mul]

theorem WideCluster.budget {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V) :
    6*(V.map curveRed).natDegree ≤ W.natDegree*B.group.card := by
  by_cases z : V.map curveRed = 0
  · simp [z]
  rw [(B.red_count rep z).2,B.inside _ le_rfl]
  apply (D.mass_bound _ _ _ (curve_rational_roots_map W)).trans
  apply Nat.mul_le_mul_right
  rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]

theorem WideCluster.budget_extra {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V)
    (dvd : D.J ∣ W) :
    6*(V.map curveRed).natDegree ≤ (W.natDegree-D.J.natDegree)*B.group.card+6*B.k := by
  by_cases z : V.map curveRed = 0
  · simp [z]
  obtain ⟨nz,count⟩ := B.red_count rep z
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr nz
  obtain ⟨R,rfl⟩ := dvd
  rw [Polynomial.map_mul] at ne
  rw [count,B.inside _ le_rfl,Polynomial.map_mul,roots_mul ne,insideRoots,Multiset.filter_add,Multiset.card_add,
    mul_add,add_comm,natDegree_mul D.nz (right_ne_zero_of_mul nz),Nat.add_sub_cancel_left]
  apply Nat.add_le_add_right
  apply (D.mass_bound _ _ _ (curve_rational_roots_map R)).trans
  apply Nat.mul_le_mul_right
  rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]

theorem WideCluster.vanish_budget (M : B.Model) {V : CurveO[X]}
    (small : (V.map curveRed).natDegree < B.group.card*7)
    (lift : ∀ i (hi : i ∈ B.group), ∃ Q : CurveO[X],
      Q.map curveRed = V.map curveRed ∧ ∀ a, Q.eval (B.point hi a) = 0) :
    V.map curveRed = 0 := by
  by_contra ne
  obtain ⟨z,inj,spec⟩ := B.residue_indices D.pu
  let f (i : Fin 6) := X-C (algebraMap F CurveResidue (z i))
  have d : ∏ i ∈ B.group, (f i)^7 ∣ V.map curveRed := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj neq
      have diff : algebraMap F CurveResidue (z i) ≠ algebraMap F CurveResidue (z j) :=
        fun e => neq (inj hi hj ((algebraMap F CurveResidue).injective e))
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr diff).isUnit).pow
    · intro i hi
      obtain ⟨Q,eq,ev⟩ := lift i hi
      have div := Polynomial.map_dvd curveRed (curve_local_div (B.point_injective hi) ev)
      rw [B.pure_factor M curveRed hi,(spec i hi).2,eq] at div
      unfold f
      rw [sub_pow_char,←map_pow]
      exact div
  have le := natDegree_le_of_dvd d ne
  rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)] at le
  exact small.not_ge (by simpa [f,natDegree_pow] using le)


end
end A066023.Parametric
