import A066023WideAllFar

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (E : WideOpening B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideOpening.growth_size (M : B.Model) (N : DiskModel D.basePoly B.origin E.radius) :
    1 ≤ ‖N.coeff‖ := by
  rw [E.base_size M N]
  exact one_le_mul_of_one_le_of_one_le (B.large_norm M) (one_le_pow₀ E.gt.le)

theorem WideOpening.all_count :
    (insideRoots D.allPoly.roots B.origin ‖E.radius‖).card = 7*B.group.card := by
  obtain ⟨M⟩ := B.model
  obtain ⟨N⟩ := disk_models D.base_ne B.origin E.radius E.ne
  obtain ⟨W⟩ := disk_models D.all_ne B.origin E.radius E.ne
  have gt := (curve_pi_small D.pu).trans_le (E.growth_size M N)
  obtain ⟨Q,w,e,red,sw⟩ := wide_seventh D.pu N gt.le
  rw [sw.mpr gt,C_0,zero_mul,add_zero] at red
  have ne : Q.map curveRed ≠ 0 := by rw [red]; exact pow_ne_zero _ N.nz
  rw [←(W.counts (pow_ne_zero _ N.nonzero) ne e).1,red,natDegree_pow,E.base_count]

theorem WideOpening.pair_cost (pair : B.group.card = 2) (small : D.v ≤ 1) :
    6*(g.natDegree-6)+3*∑ j : Fin 3,
      (insideRoots ((h-g^j.val).map (algebraMap ℚ L)).roots B.origin ‖E.radius‖).card ≤
      3*(2*g.natDegree+5) := by
  choose Q rel ne pay using fun j : Fin 3 => E.cost j.val (by omega)
  let cost (j : Fin 3) := (insideRoots ((h-g^j.val).map (algebraMap ℚ L)).roots B.origin ‖E.radius‖).card
  let out (j : Fin 3) := (((Q j).map (algebraMap ℚ L)).roots.filter (D.far ‖E.radius‖)).card
  have separate (j : Fin 3) : out j+3*cost j ≤ 2*g.natDegree+5 := by
    have a := pay j
    rw [pair] at a
    unfold cost out; omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => separate j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at total
  have av := E.outside_bound small Q rel
  have a := B.account (g^7-1) E.lower.le E.upper
  have b := B.account (g-1) E.lower.le E.upper
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,←C_1 (R := ℚ),natDegree_sub_C,
    natDegree_pow,pair] at a
  rw [Polynomial.map_sub,Polynomial.map_one,←C_1 (R := ℚ),natDegree_sub_C,pair] at b
  obtain ⟨N⟩ := disk_models D.base_ne B.origin E.radius E.ne
  have cn := E.base_count N
  rw [N.closed,pair] at cn
  have ca := E.all_count
  rw [pair] at ca
  unfold cost out at total
  unfold WideData.allPoly WideData.basePoly at *
  have := D.lo
  omega


end
end A066023.Parametric
