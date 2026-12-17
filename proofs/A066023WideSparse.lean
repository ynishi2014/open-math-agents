import A066023WideShift

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u l : L} {D : WideData g h u} {i : Fin 6}

theorem WideData.foreign_diff {p : L → Prop} [DecidablePred p] (D : WideData g h u)
    (many : 4 ≤ ((g.map (algebraMap ℚ L)-C u).roots.filter p).card) :
    ∃ (j : ℕ) (x : L) (Q : ℚ[X]), j ≤ 3 ∧ p x ∧ aeval x g = u ∧
      h-g^j = D.J*Q ∧ Q ≠ 0 ∧ Q.natDegree ≤ 28 ∧ aeval x Q = 0 := by
  obtain ⟨j,x,small,px,gx,hx⟩ := D.foreign many
  obtain ⟨Q,eq⟩ := D.extra_div j
  have non := D.diff_ne j
  rw [eq] at non
  have nq := right_ne_zero_of_mul non
  refine ⟨j,x,Q,small,px,gx,eq,nq,?_,?_⟩
  · have d := natDegree_sub_le h (g^j)
    rw [eq,natDegree_mul D.nz nq,natDegree_pow] at d
    have ub := Nat.mul_le_mul_right g.natDegree small
    have := D.degree
    have := D.dh
    have := D.hi
    omega
  · have jn : aeval x D.J ≠ 0 := by
      intro z
      have e := congrArg (aeval x) D.fac
      rw [map_sub,gx,map_one,map_mul,z,mul_zero] at e
      exact D.pu.ne_one (by decide) (sub_eq_zero.mp e)
    have e := congrArg (aeval x) eq
    rw [map_sub,map_pow,hx,gx,sub_self,map_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left jn

theorem WideData.sparse {b : Fin 7 → L} (B : CurveBranch u b) (hc : B.c = D.c i)
    (gt : ∀ a, aeval (b a) g = u^a.val)
    (sepi : ∀ j, j ≠ i → ‖B.l‖ ≤ ‖D.c j-D.c i‖) :
    ∃ j : ℕ, (curveOpen ((h-g^j).map (algebraMap ℚ L)).roots B.c ‖B.l‖).card ≤ 3 := by
  have sep (a d : Fin 6) (ne : a ≠ d) : ‖B.l‖ ≤ ‖D.c a-D.c d‖ := by
    obtain ⟨k,rfl⟩ := exponent_transitive d i
    rw [WideData.c,←curve_isometry D.pu D.A k a d]
    exact sepi _ (fun e => ne (exponent_injective k _ _ e))
  obtain ⟨M⟩ := disk_models D.base_ne (D.c i) B.l B.ne
  have many := D.outside_many M (D.big_branch B hc gt M) B.ne sep
  obtain ⟨j,x,Q,_,far,gx,eq,nq,dq,xq⟩ := D.foreign_diff many
  have lb := D.foreign_six far gx Q nq xq
  have ub := D.open_account Q i sep
  have empty : curveOpen D.extra (D.c i) ‖B.l‖ = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨mem,lt⟩ := Multiset.mem_filter.mp hx
    rw [norm_sub_rev] at lt
    exact (D.extra_far i _ sepi _ mem).not_gt lt
  have mn := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (D.diff_ne j)
  rw [eq,Polynomial.map_mul] at mn
  refine ⟨j,?_⟩
  rw [hc,eq,Polynomial.map_mul,roots_mul mn,curveOpen,Multiset.filter_add,←curveOpen,empty,zero_add,←curveOpen]
  omega


end
end A066023.Parametric
