import A066023NineCubic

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

local notation "K" => CurveResidue

theorem HigherCluster.nine_shape (M : B.Model) (pair : B.group.card = 2) (one : B.k = 1)
    {i j : Fin 6} (hi : i ∈ B.group) (hj : j ∈ B.group) (ne : i ≠ j) :
    let P := (B.input M).map curveRed
    let x := curveRed (B.point hi 0)
    let y := curveRed (B.point hj 0)
    ∃ m r a b : K, x = r+m ∧ y = -r+m ∧ a ≠ 0 ∧ b ≠ 0 ∧
      P.comp (X+C m) = ninePoly a b (curveRed (B.mu M)) ∧
      (derivative P).eval x = (derivative P).eval y := by
  intro P x y
  have diff : x ≠ y := by
    obtain ⟨A⟩ := B.output M
    unfold x y
    rw [A.origin,A.origin]
    exact fun e => ne (A.inj hi hj ((algebraMap F K).injective e))
  let r := (x-y)/2
  let m := (x+y)/2
  have rn : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr diff) nine_two
  have hx : x = r+m := by unfold r m; field_simp [nine_two]; ring
  have hy : y = -r+m := by unfold r m; field_simp [nine_two]; ring
  let T := P.comp (X+C m)
  have d : T.natDegree = 3 := by
    unfold T P
    rw [natDegree_comp,natDegree_X_add_C,mul_one,B.input_degree,pair,one]
  have ev (l) (hl : l ∈ B.group) :
      P.eval (curveRed (B.point hl 0)) = curveRed (B.mu M) := by
    unfold P
    rw [eval_map,eval₂_at_apply,HigherCluster.input,eval_add,B.vanish M,zero_add,eval_C]
  have er : T.eval r = curveRed (B.mu M) := by
    unfold T; rw [eval_comp,eval_add,eval_X,eval_C,←hx]; exact ev i hi
  have es : T.eval (-r) = curveRed (B.mu M) := by
    unfold T; rw [eval_comp,eval_add,eval_X,eval_C,←hy]; exact ev j hj
  have dr : (derivative T).eval r = (derivative P).eval x := by
    unfold T; rw [derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,
      one_mul,eval_comp,eval_add,eval_X,eval_C,←hx]
  have ds : (derivative T).eval (-r) = (derivative P).eval y := by
    unfold T; rw [derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,
      one_mul,eval_comp,eval_add,eval_X,eval_C,←hy]
  obtain ⟨a,b,c,an,bn,eq,ed⟩ := nine_cubic d rn (er.trans es.symm)
    (by rw [dr,ds]; exact B.pair_deriv M pair hi hj ne)
  have ec : c = curveRed (B.mu M) := by
    simp only [eq,ninePoly,eval_add,eval_mul,eval_C,eval_pow,eval_X] at er es
    apply mul_left_cancel₀ nine_two
    linear_combination er+es
  exact ⟨m,r,a,b,hx,hy,an,bn,ec ▸ eq,dr.symm.trans (ed.trans ds)⟩

end
end A066023.Parametric
