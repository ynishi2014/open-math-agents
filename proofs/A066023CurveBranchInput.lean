import A066023CurveSparseAffine

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u : L} {b : Fin 7 → L}

theorem curve_input_normal (pu : IsPrimitiveRoot u 7)
    (c l : L) (nl : l ≠ 0) (s : Multiset L)
    (far : ∀ r ∈ s, ‖l‖ ≤ ‖c-r‖) :
    ∃ Q : CurveO[X], ∀ x : CurveO, ‖curveIn x‖ ≤ ‖u-1‖ →
      IsUnit (Q.eval x) ∧ curveIn (Q.eval x)*(s.map (fun r => c-r)).prod =
        (s.map (fun r => c+l*curveIn x-r)).prod := by
  have lp := norm_pos_iff.mpr nl
  have empty : curveOpen s c ‖l‖ = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro r h
    obtain ⟨hr,lt⟩ := Multiset.mem_filter.mp h
    rw [norm_sub_rev] at lt
    exact (far r hr).not_gt lt
  have free (r) (hr : r ∈ s) := (mul_lt_of_lt_one_right lp (curve_pi_small pu)).le.trans (far r hr)
  obtain ⟨Q,link⟩ := curve_branch_prod pu nl 0 (by simp : c+l*curveIn 0=c)
    (by simp) s free
  simp only [empty,Multiset.card_zero,pow_zero,one_mul] at link
  refine ⟨Q,fun x hx => ⟨curveO_unit ?_,link x⟩⟩
  have lt : ‖c+l*curveIn x-c‖ < ‖l‖ := by
    rw [add_sub_cancel_left,norm_mul]
    exact mul_lt_of_lt_one_right lp (hx.trans_lt (curve_pi_small pu))
  have e := curve_near_prod _ _ s (fun r h => lt.trans_le (far r h))
  rw [←link,←sub_one_mul,norm_mul] at e
  have sm : ‖curveIn (Q.eval x)-1‖ < 1 := by
    by_contra! ge
    exact e.not_ge (le_mul_of_one_le_left (norm_nonneg _) ge)
  simpa only [sub_add_cancel,norm_one,max_eq_right sm.le] using norm_add_eq_max_of_norm_ne_norm
    (show ‖curveIn (Q.eval x)-1‖ ≠ ‖(1:L)‖ by rw [norm_one]; exact sm.ne)

/-- Construct the branch at the scale of the inverse derivative, from
any set of roots that is outside the smaller seven-point disk. -/
theorem curve_branch_of_radius (pu : IsPrimitiveRoot u 7) (c d : L)
    (s : Multiset L) (R : ℝ) (sep : ∀ r ∈ s, R < ‖c-r‖)
    (near : ∀ a, ‖b a-c‖ ≤ R)
    (fac : ∀ a, u^a.val-1 = d*(b a-c)*(s.map (fun r => b a-r)).prod)
    (gap : ∀ r ∈ s, ∀ l : L, l = (d*(s.map (fun t => c-t)).prod)⁻¹ →
      0 < ‖l‖ → ‖l‖*‖u-1‖ = ‖b 1-c‖ → ‖b 1-c‖ < ‖c-r‖ → ‖l‖ ≤ ‖c-r‖) :
    ∃ B : CurveBranch u b, B.c = c ∧ ∀ r ∈ s, ‖B.l‖ ≤ ‖c-r‖ := by
  let k := d*(s.map (fun r => c-r)).prod
  let l := k⁻¹
  have norm (a) : ‖u^a.val-1‖ = ‖k‖*‖b a-c‖ := by
    have e := curve_near_prod (b a) c s (fun r hr => (near a).trans_lt (sep r hr))
    have same := norm_add_eq_max_of_norm_ne_norm e.ne
    rw [sub_add_cancel,max_eq_right e.le] at same
    unfold k
    rw [fac,norm_mul,norm_mul,same,norm_mul,mul_right_comm]
  have at1 : ‖u-1‖ = ‖k‖*‖b 1-c‖ := by simpa using norm 1
  have kn : k ≠ 0 := by
    intro z
    rw [z,norm_zero,zero_mul] at at1
    exact (curve_pi_pos pu).ne' at1
  have ln := inv_ne_zero kn
  have bound (a) : ‖(b a-c)/l‖ = ‖u^a.val-1‖ := by
    unfold l
    rw [div_inv_eq_mul,norm_mul,mul_comm,norm]
  have far (r) (hr : r ∈ s) : ‖l‖ ≤ ‖c-r‖ := by
    have p := norm_pos_iff.mpr ln
    have lt : ‖b 1-c‖ < ‖c-r‖ := (near _).trans_lt (sep r hr)
    have hl : ‖l‖*‖u-1‖ = ‖b 1-c‖ := by
      rw [at1,←mul_assoc,←norm_mul,show l*k=1 from inv_mul_cancel₀ kn,norm_one,one_mul]
    exact gap r hr l rfl p hl lt
  have small (a) : ‖(b a-c)/l‖ ≤ ‖u-1‖ := by
    rw [bound]
    have e := (curve_residue_power pu a.val).le
    rwa [norm_div,div_le_iff₀ (curve_pi_pos pu),one_mul] at e
  let x (a) := curveInt _ ((small a).trans (curve_pi_small pu).le)
  have coord (a) : c+l*curveIn (x a) = b a := by
    unfold x; rw [curveInt_val,mul_div_cancel₀ _ ln]; abel
  obtain ⟨Q,hQ⟩ := curve_input_normal pu c l ln s far
  let P := 1+X*Q
  have g (a) : curveIn (P.eval (x a)) = u^a.val := by
    have link := (hQ (x a) (small a)).2
    rw [coord] at link
    unfold P
    rw [eval_add,eval_one,eval_mul,eval_X,map_add,map_one,map_mul,add_comm,
      ←eq_sub_iff_add_eq,fac,←link]
    have v : curveIn (x a) = (b a-c)*k := div_inv_eq_mul _ _
    rw [v]
    unfold k
    ring
  have inj : Function.Injective x := by
    intro a j eq
    have e := g a
    rw [eq,g] at e
    exact Fin.ext (pu.pow_inj j.isLt a.isLt e).symm
  have pure : (localFactor x).map curveMod = X^7 := by
    have eq := curve_local_factor_reduction curveMod inj (P := P) (Q := Q) (c := 0) (d := 1)
      (by simp [P]) (fun a => by
        apply curveIn_inj
        rw [map_pow,map_pow,g,map_one,←pow_mul,mul_comm a.val,pow_mul,pu.pow_eq_one,one_pow,
          one_pow]) (fun a => (hQ (x a) (small a)).1)
    simpa using eq
  exact ⟨⟨c,l,ln,x,coord,small,P,g,pure⟩,rfl,far⟩

theorem curve_branch_of_product (pu : IsPrimitiveRoot u 7) (c d : L)
    (s : Multiset L) (R : ℝ) (sep : ∀ r ∈ s, R < ‖c-r‖)
    (near : ∀ a, ‖b a-c‖ ≤ R)
    (fac : ∀ a, u^a.val-1 = d*(b a-c)*(s.map (fun r => b a-r)).prod)
    (field : (d*(s.map (fun r => c-r)).prod)⁻¹ ∈ ℚ⟮u⟯)
    (roots : ∀ r ∈ s, c-r ∈ ℚ⟮u⟯) :
    ∃ B : CurveBranch u b, B.c = c ∧ ∀ r ∈ s, ‖B.l‖ ≤ ‖c-r‖ := by
  apply curve_branch_of_radius pu c d s R sep near fac
  intro r hr l eq p hl lt
  subst l
  by_contra! large
  have e := curve_field_gap pu (div_mem (roots r hr) field)
    (by rw [norm_div,div_lt_iff₀ p,one_mul]; exact large)
  rw [norm_div,div_le_iff₀ p,mul_comm,hl] at e
  exact lt.not_ge e

end
end A066023.Parametric
