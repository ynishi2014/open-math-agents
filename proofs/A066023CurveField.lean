import A066023CurveSevenMod

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped IntermediateField

theorem curve_member_polynomial {u x : L} (pu : IsPrimitiveRoot u 7)
    (mem : x ∈ ℚ⟮u⟯) : ∃ Q : ℚ[X], aeval u Q = x := by
  have iu : IsIntegral ℚ u := (pu.isIntegral (by decide)).tower_top
  change x ∈ (ℚ⟮u⟯).toSubalgebra at mem
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic iu.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at mem
  exact mem

theorem curve_field_gap {u x : L} (pu : IsPrimitiveRoot u 7)
    (mem : x ∈ ℚ⟮u⟯) (lt : ‖x‖ < 1) : ‖x‖ ≤ ‖u-1‖ := by
  obtain ⟨Q,rfl⟩ := curve_member_polynomial pu mem
  by_cases z : aeval u Q = 0
  · simp [z]
  obtain ⟨k,hk⟩ := curve_integer_order pu Q z
  have anti := zpow_right_strictAnti₀ (curve_pi_pos pu) (curve_pi_small pu)
  rw [hk] at lt ⊢
  have pos : 0 < k := anti.lt_iff_gt.mp (by simpa using lt)
  simpa using anti.antitone (show 1 ≤ k by omega)

theorem curve_field_residue {u x : L} (pu : IsPrimitiveRoot u 7)
    (mem : x ∈ ℚ⟮u⟯) (le : ‖x‖ ≤ 1) :
    ∃ a : Fin 7, ‖x - (a.val : L)‖ ≤ ‖u-1‖ := by
  obtain ⟨P,hp⟩ := curve_member_polynomial pu mem
  obtain ⟨q,unit,close⟩ := curve_approx_rat pu P (by rwa [hp])
  rw [hp] at close
  have eq : algebraMap ℚ L q = algebraMap ℚ_[7] L (q : ℚ_[7]) := by
    rw [IsScalarTower.algebraMap_eq ℚ ℚ_[7] L]; rfl
  rw [eq,PadicAlgCl.norm_extends] at unit
  let z : ℤ_[7] := ⟨q,unit⟩
  have lt : ‖(q : ℚ_[7]) - (z.zmodRepr : ℚ_[7])‖ < 1 := by
    simpa only [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] using
      PadicInt.norm_sub_zmodRepr_lt_one z
  rw [←PadicAlgCl.norm_extends 7,map_sub,map_natCast,←eq] at lt
  refine ⟨⟨z.zmodRepr,z.zmodRepr_lt_p⟩,?_⟩
  apply curve_field_gap pu (sub_mem mem (natCast_mem _ _))
  exact (curve_ultra _ (algebraMap ℚ L q) _).trans_lt (max_lt (close.trans_lt (curve_pi_small pu)) lt)

theorem curve_frobenius_nat {S : Type*} [CommRing S] [CharP S 7] (n : ℕ) :
    (n : S)^7 = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_pow_char,ih,one_pow]

theorem curve_field_frobenius {u : L} (pu : IsPrimitiveRoot u 7) {x : CurveO}
    (mem : curveIn x ∈ ℚ⟮u⟯) :
    ∃ a : Fin 7, (curveMod x)^7 = a.val ∧ curveRed x = a.val := by
  obtain ⟨a,h⟩ := curve_field_residue pu mem (curveIn_bound _)
  have hp : ‖curveIn x - curveIn (a.val : CurveO)‖ ≤ ‖u-1‖ := by rwa [map_natCast]
  refine ⟨a,?_,?_⟩
  · rw [curveMod_pow pu hp,map_natCast,curve_frobenius_nat]
  · rw [←map_natCast curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub]
    exact hp.trans_lt (curve_pi_small pu)

end
end A066023.Parametric
