import A066023WideCharge

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u x : L} (D : WideData g h u)

theorem wide_multiplicity {P Q : L[X]} (ne : P-Q ≠ 0)
    (eq : P.eval x = Q.eval x) (nz : Q.eval x ≠ 0) :
    P^7-Q^7 ≠ 0 ∧ rootMultiplicity x (P^7-Q^7) = rootMultiplicity x (P-Q) := by
  let A := ∑ i ∈ Finset.range 7, P^i*Q^(7-1-i)
  have fac : A*(P-Q) = P^7-Q^7 := geom_sum₂_mul P Q 7
  have z : ¬ IsRoot A x := by
    have e : A.eval x = 7*Q.eval x^6 := by
      simp only [A,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
        eval_add,eval_mul,eval_pow,eq]
      norm_num
      ring
    rw [IsRoot,e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  have n : A*(P-Q) ≠ 0 := mul_ne_zero (by intro t; apply z; simp [t]) ne
  rw [←fac,rootMultiplicity_mul n,rootMultiplicity_eq_zero z,zero_add]
  exact ⟨n,rfl⟩

theorem WideData.ordinary_count (gx : aeval x g = 1) :
    D.allPoly.roots.count x = D.basePoly.roots.count x := by
  have v := wide_multiplicity (x := x) (P := g.map (algebraMap ℚ L)) (Q := 1)
    D.base_ne (by rw [eval_map_algebraMap,gx,eval_one]) (by simp)
  rw [one_pow] at v
  rw [count_roots,count_roots]
  exact v.2

theorem WideData.transfer (gx : (aeval x g)^7 = 1) (not1 : aeval x g ≠ 1)
    (j : ℕ) (lab : aeval x h = (aeval x g)^j) {Q : ℚ[X]} (rel : h-g^j = D.J*Q) :
    D.allPoly.roots.count x ≤ (Q.map (algebraMap ℚ L)).roots.count x := by
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (D.diff_ne j)
  have nu := ne
  rw [Polynomial.map_sub,Polynomial.map_pow] at nu
  have ng : aeval x g ≠ 0 := by intro e; rw [e,zero_pow (by decide)] at gx; exact zero_ne_one gx
  obtain ⟨n,e⟩ := wide_multiplicity (x := x) nu
    (by rw [eval_map_algebraMap,eval_pow,eval_map_algebraMap,lab])
    (by rw [eval_pow,eval_map_algebraMap]; exact pow_ne_zero _ ng)
  have dv := Polynomial.map_dvd (algebraMap ℚ L) D.dv
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_one] at dv
  have step : D.allPoly ∣ ((g.map (algebraMap ℚ L))^j)^7-1 := by
    rw [←pow_mul,mul_comm j,pow_mul]
    simpa using sub_dvd_pow_sub_pow ((g.map (algebraMap ℚ L))^7) 1 j
  have d := dvd_sub dv step
  rw [sub_sub_sub_cancel_right] at d
  have jn : ¬ IsRoot (D.J.map (algebraMap ℚ L)) x := by
    rw [IsRoot,eval_map_algebraMap]
    intro z
    have e := congrArg (aeval x) D.fac
    rw [map_sub,map_one,map_mul,z,mul_zero] at e
    exact not1 (sub_eq_zero.mp e)
  rw [count_roots,count_roots]
  apply (rootMultiplicity_le_rootMultiplicity_of_dvd n d x).trans
  rw [rel,Polynomial.map_mul] at ne
  rw [e,←Polynomial.map_pow,←Polynomial.map_sub,rel,Polynomial.map_mul,
    rootMultiplicity_mul ne,rootMultiplicity_eq_zero jn,zero_add]


end
end A066023.Parametric
