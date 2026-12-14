import A066023HigherCubic

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)
local notation "S" => CurveModSeven

theorem higher_reciprocal_row (pu : IsPrimitiveRoot u 7)
    {T : Finset (Fin 6)} (size : T.card = 3) {z : Fin 6 → F} (inj : Set.InjOn z T)
    (nz : ∀ i ∈ T, z i ≠ 0)
    {V P : S[X]} (dv : V.natDegree ≤ 14) (dp : P.natDegree ≤ 15)
    (kill : P.coeff 2 = 0) (unit : ∃ c : S, IsUnit c ∧ P.coeff 9 = curveWeight pu*c)
    (div : ∀ i ∈ T, X^7-C (algebraMap F S (z i)) ∣ V-C (curveMod (curveKappa pu i))*P) :
    False := by
  obtain ⟨c,⟨r,rfl⟩,eq⟩ := unit
  have rev : Set.InjOn (fun i => (z i)⁻¹) T :=
    fun _ hi _ hj h => inj hi hj (inv_injective h)
  apply higher_triple_obstruction pu (by omega : 2 < T.card) rev
    (↑(r⁻¹)*V.coeff 9) (↑(r⁻¹)*V.coeff 2)
  intro i hi
  let a := curveMod (curveKappa pu i)
  have low : (V-C a*P).natDegree < 21 :=
    (natDegree_sub_le ..).trans_lt (max_lt (by omega) ((natDegree_C_mul_le ..).trans_lt (by omega)))
  have e := higher_zero_row low (div i hi) 2 (by decide)
  have vz : V.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have pz : P.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num only [coeff_sub,coeff_C_mul,show 2+7 = (9:ℕ) from rfl,show 2+14 = (16:ℕ) from rfl,
    kill,vz,pz,eq] at e
  let t := algebraMap F S (z i)
  let t' := algebraMap F S ((z i)⁻¹)
  have revt : t'*t = 1 := by unfold t' t; rw [←map_mul,inv_mul_cancel₀ (nz _ hi),map_one]
  have inv : (↑(r⁻¹):S)*↑r = 1 := by simp
  change ↑(r⁻¹)*V.coeff 9+↑(r⁻¹)*V.coeff 2*t' = curveWeight pu*a
  change V.coeff 2 - a*0 + t*(V.coeff 9 - a*(curveWeight pu*↑r)) + t^2*(0-a*0) = 0 at e
  linear_combination (↑(r⁻¹):S)*t'*e -
    (↑(r⁻¹):S)*(V.coeff 9-a*(curveWeight pu*↑r))*revt + a*curveWeight pu*inv

theorem HigherCluster.triple_high {M : B.Model} (A : B.Output M)
    (tr : B.group.card = 3) (high : 2 ≤ D.v) : False := by
  obtain ⟨r,v,_,diff,a,ne,eq⟩ := B.triple_shape A tr high
  obtain ⟨dp,kill,unit⟩ := B.cubic_coeff ne eq
  let V := (C (curveWeight D.pu)*A.V.map curveMod).comp (X+C (algebraMap F S r))
  have dv : V.natDegree ≤ 14 := (higher_shift_degree ..).trans (B.triple_bounds A tr).2.1
  let z (i : Fin 6) := A.z i-r
  have inj : Set.InjOn z B.group := fun _ hi _ hj e => A.inj hi hj (sub_left_inj.mp e)
  apply higher_reciprocal_row D.pu tr inj (fun i hi => sub_ne_zero.mpr (diff i hi)) dv dp kill unit
  intro i hi
  have e := higher_shift_div (algebraMap F S r) (by rw [←map_pow,ZMod.pow_card])
    (B.weighted A i hi)
  rw [v,C_mul_comp (p := ((B.input M).map curveMod)^3),pow_comp] at e
  unfold z
  rw [map_sub,higher_shift_map]
  exact e

theorem HigherCluster.no_triple_eight (tr : B.group.card = 3) (deg : g.natDegree = 8) :
    False := by
  obtain ⟨M⟩ := B.model
  obtain ⟨A⟩ := B.output M
  exact B.triple_high A tr (B.triple_eight_left tr deg).1

theorem HigherCluster.full_eight (deg : g.natDegree = 8) : B.group = Finset.univ := by
  rcases B.sizes with p|t|f
  · exact (B.no_pair_eight p deg).elim
  · exact (B.no_triple_eight t deg).elim
  · exact f

end
end A066023.Parametric
