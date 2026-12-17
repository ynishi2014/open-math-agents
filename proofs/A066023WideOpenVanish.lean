import A066023WideOutput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7



variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)

/-- A degree bound on the rational quotient controls even a single
residue disk. Roots of the residual factor lie outside all six open disks. -/
theorem WideCluster.open_vanish (M : B.Model) {W : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep W m V) (dvd : D.J ∣ W)
    (small : W.natDegree < 42+D.J.natDegree)
    (Q : CurveO[X]) (eq : Q.map curveRed = V.map curveRed)
    (ev : ∀ a, Q.eval (B.point B.main_mem a) = 0) : V.map curveRed = 0 := by
  by_contra nz
  obtain ⟨wn,_⟩ := B.red_count rep nz
  have mn : m ≠ 0 := by
    intro z
    have h := B.link rep
    rw [z,C_0,zero_mul] at h
    exact nz (by rw [Polynomial.map_injective curveIn curveIn_inj
      (h.trans (Polynomial.map_zero _).symm),Polynomial.map_zero])
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr wn
  obtain ⟨N⟩ := disk_models ne B.origin B.scale B.scale_ne
  have inside := (N.counts (inv_ne_zero mn) nz (by
    rw [B.link rep,←mul_assoc,←map_mul,inv_mul_cancel₀ mn,C_1,one_mul])).2 (B.point B.main_mem 0)
  rw [B.point_eval,D.at_zero] at inside
  have dv := Polynomial.map_dvd curveRed (curve_local_div (B.point_injective B.main_mem) ev)
  rw [B.pure_factor M curveRed B.main_mem,eq,map_pow (C : CurveResidue →+* CurveResidue[X]),
    ←sub_pow_char] at dv
  have big : 6 < rootMultiplicity (curveRed (B.point B.main_mem 0)) (V.map curveRed) :=
    lt_of_not_ge (fun e => (rootMultiplicity_le_iff nz _ _).mp e dv)
  rw [inside] at big
  have sep (j) (nj : j ≠ B.main) : ‖B.scale‖ ≤ ‖D.c j-D.c B.main‖ := by
    simpa only [D.at_zero] using B.minimum j _ nj
  have empty : curveOpen D.extra (D.c B.main) ‖B.scale‖ = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨mem,lt⟩ := Multiset.mem_filter.mp hx
    rw [norm_sub_rev] at lt
    exact (D.extra_far _ _ sep _ mem).not_gt lt
  obtain ⟨R,rfl⟩ := dvd
  rw [Polynomial.map_mul] at ne
  rw [Polynomial.map_mul,roots_mul ne,curveOpen,Multiset.filter_add,←curveOpen,empty,zero_add,
    ←curveOpen] at big
  rw [natDegree_mul D.nz (right_ne_zero_of_mul wn)] at small
  have := D.open_bound _ _ sep R
  omega



end
end A066023.Parametric
