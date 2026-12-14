import A066023CurveResidueCount

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable (D : HigherData g h u)

theorem curve_rational_roots_map (P : ℚ[X]) (σ : L ≃ₐ[ℚ] L) :
    (P.map (algebraMap ℚ L)).roots.map σ = (P.map (algebraMap ℚ L)).roots := by
  have e := (IsAlgClosed.splits (P.map (algebraMap ℚ L))).roots_map_of_injective
    (i := σ.toRingEquiv.toRingHom) σ.injective
  have eq : σ.toRingEquiv.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ L :=
    RingHom.ext (fun x => σ.commutes x)
  rw [Polynomial.map_map,eq] at e
  exact e.symm

theorem curve_rotation_field (pu : IsPrimitiveRoot u 7) (σ : L ≃ₐ[ℚ] L)
    {x : L} (mem : x ∈ ℚ⟮u⟯) : σ x ∈ ℚ⟮u⟯ := by
  obtain ⟨P,rfl⟩ := curve_member_polynomial pu mem
  obtain ⟨n,_,e⟩ := pu.eq_pow_of_pow_eq_one
    (show (σ u)^7 = 1 by rw [←map_pow,pu.pow_eq_one,map_one])
  rw [←aeval_algHom_apply,←e]
  let K := ℚ⟮u⟯
  let t : K := ⟨u^n,pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) _⟩
  have h : aeval (u^n) P = K.val (aeval t P) := aeval_algHom_apply K.val t P
  rw [h]; exact (aeval t P).property

theorem HigherData.other_map (σ : L ≃ₐ[ℚ] L) : D.other.map σ = D.other := by
  have e : D.allPoly.roots.map σ = D.allPoly.roots := by
    have h := curve_rational_roots_map (g^7-1) σ
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one] at h
    exact h
  have eq (x : L) : σ x ∈ ℚ⟮u⟯ ↔ x ∈ ℚ⟮u⟯ :=
    ⟨fun hx => by simpa using curve_rotation_field D.pu σ.symm hx,
      curve_rotation_field D.pu σ⟩
  unfold HigherData.other
  conv_rhs => rw [←e,Multiset.filter_map]
  simp only [Function.comp_def,eq]

def HigherData.group (r : ℝ) (i : Fin 6) :=
  Finset.univ.filter (fun j => ‖D.c j-D.c i‖ ≤ r)

theorem HigherData.group_le (r : ℝ) (i j : Fin 6) :
    (D.group r i).card ≤ (D.group r j).card := by
  obtain ⟨k,hk⟩ := exponent_transitive i j
  apply Finset.card_le_card_of_injOn (exponentMul k)
  · intro a ha
    apply Finset.mem_filter.mpr
    rw [←hk,HigherData.c,curve_isometry D.pu]
    exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ => exponent_injective k _ _

theorem HigherData.mass_bound (r : ℝ) (i : Fin 6) (s : Multiset L)
    (inv : ∀ σ : L ≃ₐ[ℚ] L, s.map σ = s) :
    6*(insideRoots s (D.c i) r).card ≤ s.card*(D.group r i).card := by
  have sum (t : Multiset L) :
      ∑ j, (insideRoots t (D.c j) r).card ≤ t.card*(D.group r i).card := by
    induction t using Multiset.induction_on with
    | empty => simp [insideRoots]
    | @cons x t ih =>
      let T := Finset.univ.filter (fun j => ‖x-D.c j‖ ≤ r)
      have bound : T.card ≤ (D.group r i).card := by
        rcases T.eq_empty_or_nonempty with e|⟨j,hj⟩
        · simp [e]
        apply le_trans _ (D.group_le r j i)
        apply Finset.card_le_card
        intro k hk
        have a := (Finset.mem_filter.mp hk).2
        rw [norm_sub_rev] at a
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(curve_ultra _ x _).trans
          (max_le a (Finset.mem_filter.mp hj).2)⟩
      have step (j : Fin 6) : (insideRoots (x ::ₘ t) (D.c j) r).card =
          (insideRoots t (D.c j) r).card + if j ∈ T then 1 else 0 := by
        by_cases h : ‖x-D.c j‖ ≤ r <;> simp [T,insideRoots,h]
      simp only [step,Finset.sum_add_distrib,Multiset.card_cons,add_mul,one_mul]
      apply Nat.add_le_add ih
      simpa [←Finset.sum_filter] using bound
  have same (j) : (insideRoots s (D.c j) r).card = (insideRoots s (D.c i) r).card := by
    obtain ⟨k,rfl⟩ := exponent_transitive j i
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
    unfold insideRoots HigherData.c
    conv_rhs => rw [←inv σ,←curve_centers_rotate D.pu D.A k σ su,Multiset.filter_map,
      Multiset.card_map]
    simp only [Function.comp_def,←map_sub,iso]
  have le := sum s
  simpa only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using le

end
end A066023.Parametric
