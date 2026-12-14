import A066023DegreeSevenClosest

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u : L} {g h : ℚ[X]}

/-- The rational disk can use the same upper radius as the six
conjugate disks, even when its minimal radius is strictly smaller. -/
theorem degree_seven_boundaries (deg : g.natDegree = 7)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    ∃ (A : ℚ[X]) (r : ℚ) (R : ℝ), 0 < R ∧ (∃ x ∈ ℚ⟮u⟯, ‖x‖ = R) ∧
      (∀ i, aeval (curveCenters A u i) g = 1 ∧ aeval (curveCenters A u i) h = u^(i.val+1)) ∧
      (aeval (algebraMap ℚ L r) g = 1 ∧ aeval (algebraMap ℚ L r) h = 1) ∧
      (∀ i j, i ≠ j → R < ‖curveCenters A u i - curveCenters A u j‖) ∧
      (∀ i, R < ‖curveCenters A u i - algebraMap ℚ L r‖) ∧
      (∀ i, ∃ t, ‖t-curveCenters A u i‖ = R ∧ ‖aeval t g - 1‖ = ‖u-1‖) ∧
      (∃ t, ‖t-algebraMap ℚ L r‖ = R ∧ ‖u-1‖ ≤ ‖aeval t g - 1‖) := by
  obtain ⟨D,A,q,r,nq,_,_,_,e,gr,hr,_,sec⟩ := degree_seven_factors deg sm dv bad
  obtain ⟨b,inj,hb⟩ := degree_seven_primitive_points deg sm dv bad pu
  let z := algebraMap ℚ L r
  let B := A-C r
  let c := curveCenters A u
  have shift (i) : curveCenters B u i = c i-z := by
    unfold B c curveCenters; rw [map_sub,aeval_C]
  have fac (t : L) : aeval t g - 1 = algebraMap ℚ L q * (t-z) *
      ∏ i, ((t-z)-curveCenters B u i) := by
    have d : aeval t D = ∏ i, (t-c i) := by
      rw [←eval_map_algebraMap,(sec u pu).2.2,eval_prod]
      simp only [eval_sub,eval_X,eval_C]; rfl
    rw [←map_one (aeval t : ℚ[X] →ₐ[ℚ] L),←map_sub,e,map_mul,d,map_mul,aeval_C,
      map_sub,aeval_X,aeval_C,mul_comm]
    simp only [shift,sub_sub_sub_cancel_right,z]
  have atOne (i) : aeval (c i) g = 1 ∧ aeval (c i) h = u^(i.val+1) := by
    have s := sec _ (curve_primitive_pow pu i)
    refine ⟨sub_eq_zero.mp ?_,s.2.1⟩
    have f := congrArg (aeval (c i)) e
    have d : aeval (c i) D = 0 := s.1
    rwa [map_sub,map_one,map_mul,d,zero_mul] at f
  let x (j) := b j-z
  have fib (j) : x j ∈ ℚ⟮u⟯ ∧ u-1 = algebraMap ℚ L q * x j * ∏ i, (x j-curveCenters B u i) :=
    ⟨sub_mem (hb j).1 (IntermediateField.algebraMap_mem _ _),
      by have f := fac (b j); rw [(hb j).2.1] at f; exact f⟩
  obtain ⟨j,i,same,near,least⟩ := degree_seven_witness pu nq x
    (fun _ _ he => inj (sub_left_inj.mp he)) fib
  let R := ‖b j-c i‖
  have distance (k) : x j-curveCenters B u k = b j-c k := by
    rw [shift]; unfold x; abel
  rw [distance] at near
  have ne : b j ≠ c i := fun h => pu.ne_one (by decide)
    (((hb j).2.1.symm.trans (congrArg (fun t => aeval t g) h)).trans (atOne i).1)
  refine ⟨A,r,R,norm_pos_iff.mpr (sub_ne_zero.mpr ne),
    ⟨b j-c i, sub_mem (hb j).1 (curve_centers_mem A i u),rfl⟩,atOne,?_,?_,?_,?_,?_⟩
  · simp only [aeval_def,eval₂_at_apply,gr,hr,map_one,and_self]
  · intro k l diff
    obtain ⟨s,hs⟩ := exponent_transitive i k
    obtain ⟨m,hm⟩ := (Finite.surjective_of_injective (f := exponentMul s)
      (fun _ _ => exponent_injective s _ _)) l
    have gt := least m (fun eq => diff (hs.symm.trans (eq ▸ hm)))
    rw [distance,distance] at gt
    have iso := curve_isometry pu A s i m
    rw [hs,hm] at iso
    rw [iso]
    exact (lt_max_iff.mp (gt.trans_le (curve_ultra _ (c i) _))).resolve_left (lt_irrefl _)
  · intro k
    rw [←show curveCenters B u k = curveCenters A u k-algebraMap ℚ L r from shift k,same]
    exact near
  · intro k
    obtain ⟨s,rfl⟩ := exponent_transitive i k
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu s)
    refine ⟨σ (b j),?_,?_⟩
    · rw [←curve_centers_rotate pu A s σ su,←map_sub,iso]
    · rw [aeval_algHom_apply,(hb j).2.1,su]
      exact curve_pi_eq (curve_primitive_pow pu s) pu
  · refine ⟨(b j-c i)+z,?_,?_⟩
    · change ‖b j-c i+z-z‖ = R
      rw [add_sub_cancel_right]
    · rw [fac,add_sub_cancel_right,←distance i]
      exact degree_seven_origin_bound (fib j).2 same i (by rw [distance]; exact near)

end
end A066023.Parametric
