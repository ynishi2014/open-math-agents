import A066023CurveTraceAffine

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u : L}

def curveOpen (s : Multiset L) (c : L) (R : ℝ) :=
  s.filter (fun r => ‖r-c‖ < R)

theorem curve_open_sum {I : Type} [Fintype I] {c : I → L} {r : I → ℝ}
    (sep : ∀ i j, i ≠ j → r i ≤ ‖c i-c j‖) (s : Multiset L) :
    ∑ i, (curveOpen s (c i) (r i)).card ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [curveOpen]
  | @cons x s ih =>
    have add (i) : (curveOpen (x ::ₘ s) (c i) (r i)).card =
        (curveOpen s (c i) (r i)).card + if ‖x-c i‖ < r i then 1 else 0 := by
      by_cases yes : ‖x-c i‖ < r i <;> simp [curveOpen,yes]
    simp only [add,Finset.sum_add_distrib,Multiset.card_cons]
    apply Nat.add_le_add ih
    by_cases hit : ∃ i, ‖x-c i‖ < r i
    · obtain ⟨i,hi⟩ := hit
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ ne
        have no : ¬ ‖x-c j‖ < r j := by
          intro hj
          have a := hj.trans_le (sep j i ne)
          have b := hi.trans_le (sep i j ne.symm)
          rw [norm_sub_rev x (c j)] at a
          rw [norm_sub_rev (c i) (c j)] at b
          exact (curve_ultra (c j) x (c i)).not_gt (max_lt a b)
        simp [no]
      · simp
    · push Not at hit
      simp [not_lt.mpr (hit _)]

theorem curve_sparse_open {c : Fin 6 → L} {r : Fin 6 → ℝ}
    (sep : ∀ i j, i ≠ j → r i ≤ ‖c i-c j‖)
    (s : Multiset L) (bound : s.card < 24) : ∃ i, (curveOpen s (c i) (r i)).card ≤ 3 := by
  by_contra! no
  have lb : ∑ _ : Fin 6, 4 ≤ ∑ i, (curveOpen s (c i) (r i)).card :=
    Finset.sum_le_sum (fun i _ => no i)
  have h := lb.trans (curve_open_sum sep _)
  norm_num at h
  omega

/-- Coordinates on a branch where G-1 has a simple zero and unit
linear term. The open disk can touch other such disks at the boundary. -/
structure CurveBranch (u : L) (b : Fin 7 → L) where
  c : L
  l : L
  ne : l ≠ 0
  x : Fin 7 → CurveO
  coord : ∀ a, c+l*curveIn (x a) = b a
  close : ∀ a, ‖curveIn (x a)‖ ≤ ‖u-1‖
  P : CurveO[X]
  input : ∀ a, curveIn (P.eval (x a)) = u^a.val
  pure : (localFactor x).map curveMod = X^7

theorem curve_branch_points_dist {b : Fin 7 → L} (pu : IsPrimitiveRoot u 7)
    (B : CurveBranch u b) (a j : Fin 7) (ne : a ≠ j) :
    ‖B.l‖*‖u-1‖ ≤ ‖b a-b j‖ := by
  have nd : u^a.val ≠ u^j.val := fun e => ne (Fin.ext (pu.pow_inj a.isLt j.isLt e))
  let w := u^a.val/u^j.val
  have nz := pow_ne_zero j.val (pu.ne_zero (by decide))
  have pr : IsPrimitiveRoot w 7 := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 7)
    · exact (mem_nthRootsFinset (by decide) _).mpr (by
        unfold w
        rw [div_pow,←pow_mul,←pow_mul,mul_comm a.val,mul_comm j.val,pow_mul,pow_mul,
        pu.pow_eq_one,one_pow,one_pow,div_one])
    · exact (div_eq_one_iff_eq nz).not.mpr nd
  have eq : ‖u^a.val-u^j.val‖ = ‖u-1‖ := by
    have e := curve_pi_eq pr pu
    have n : ‖u‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 7 ≠ 0)).mp
      (by rw [←norm_pow,pu.pow_eq_one,norm_one,one_pow])
    unfold w at e
    rwa [div_sub_one nz,norm_div,norm_pow,n,one_pow,div_one] at e
  rw [←B.coord,←B.coord,add_sub_add_left_eq_sub,←mul_sub,norm_mul,←eq,←B.input,←B.input,
    ←map_sub,←map_sub]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply curveO_dvd.mp
  simpa using (_root_.map_dvd (evalRingHom (B.x a)) (X_sub_C_dvd_sub_C_eval (p := B.P) (a := B.x j)))

theorem curve_branch_free_point {b : Fin 7 → L} (pu : IsPrimitiveRoot u 7)
    (B : CurveBranch u b) (s : Multiset L) (bound : (curveOpen s B.c ‖B.l‖).card ≤ 3) :
    ∃ i, ∀ r ∈ s, ‖B.l‖*‖u-1‖ ≤ ‖b i-r‖ := by
  let t := curveOpen s B.c ‖B.l‖
  let d := ‖B.l‖*‖u-1‖
  have lt : d < ‖B.l‖ := mul_lt_of_lt_one_right (norm_pos_iff.mpr B.ne) (curve_pi_small pu)
  by_contra! no
  have pos (i) : 1 ≤ (curveOpen t (b i) d).card := by
    obtain ⟨r,hr,e⟩ := no i
    have dist : ‖b i-B.c‖ ≤ d := by
      rw [←B.coord,add_sub_cancel_left,norm_mul]
      exact mul_le_mul_of_nonneg_left (B.close i) (norm_nonneg _)
    rw [norm_sub_rev] at e
    apply Multiset.card_pos.mpr
    intro he
    have m : r ∈ curveOpen t (b i) d := Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr
      ⟨hr,(curve_ultra _ (b i) _).trans_lt (max_lt (e.trans lt) (dist.trans_lt lt))⟩,e⟩
    simp [he] at m
  have le := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => pos i)).trans
    ((curve_open_sum (c := b) (r := fun _ => d) (curve_branch_points_dist pu B) t).trans bound)
  norm_num at le

theorem curve_branch_prod (pu : IsPrimitiveRoot u 7) {c l t : L} (nl : l ≠ 0)
    (x₀ : CurveO) (at0 : c+l*curveIn x₀ = t) (small : ‖curveIn x₀‖ ≤ ‖u-1‖)
    (s : Multiset L) (free : ∀ r ∈ s, ‖l‖*‖u-1‖ ≤ ‖t-r‖) :
    ∃ P : CurveO[X], ∀ x : CurveO,
      curveIn (P.eval x) * (s.map (fun r => t-r)).prod =
      (u-1)^(curveOpen s c ‖l‖).card * (s.map (fun r => c+l*curveIn x-r)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by simp [curveOpen]⟩
  | @cons r s ih =>
    obtain ⟨Q,hQ⟩ := ih (fun z hz => free z (by simp [hz]))
    have lp := norm_pos_iff.mpr nl
    have far := free r (by simp)
    have tp := (mul_pos lp (curve_pi_pos pu)).trans_le far
    let e : ℕ := if ‖r-c‖ < ‖l‖ then 1 else 0
    let k := (u-1)^e
    have kl : ‖k‖ ≤ 1 := by
      unfold k; rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (curve_pi_small pu).le
    have kd : ‖k*l/(t-r)‖ ≤ 1 := by
      rw [norm_div,div_le_iff₀ tp,one_mul,norm_mul]
      by_cases inside : ‖r-c‖ < ‖l‖
      · simpa [k,e,inside,mul_comm] using far
      · have lt : ‖t-c‖ < ‖l‖ := by
          rw [←at0,add_sub_cancel_left,norm_mul]
          exact mul_lt_of_lt_one_right lp (small.trans_lt (curve_pi_small pu))
        have rad := (curve_ultra r t c)
        rw [norm_sub_rev r t] at rad
        exact (mul_le_of_le_one_left lp.le kl).trans
          ((le_max_iff.mp ((le_of_not_gt inside).trans rad)).resolve_right lt.not_ge)
    let U := C (curveInt k kl) + C (curveInt _ kd)*(X-C x₀)
    have link (x : CurveO) : curveIn (U.eval x)*(t-r) = k*(c+l*curveIn x-r) := by
      unfold U
      rw [eval_add,eval_C,eval_mul,eval_C,eval_sub,eval_X,eval_C,map_add,map_mul,
        map_sub,curveInt_val,curveInt_val,add_mul,mul_right_comm _ _ (t-r),
        div_mul_cancel₀ _ (norm_pos_iff.mp tp),←at0]
      ring
    have count : (curveOpen (r ::ₘ s) c ‖l‖).card = e+(curveOpen s c ‖l‖).card := by
      by_cases inside : ‖r-c‖ < ‖l‖ <;> simp [e,curveOpen,inside,add_comm]
    refine ⟨U*Q,fun x => ?_⟩
    rw [eval_mul,map_mul,count,pow_add,Multiset.map_cons,Multiset.prod_cons,
      Multiset.map_cons,Multiset.prod_cons,mul_mul_mul_comm,link,hQ]
    unfold k
    ring

end
end A066023.Parametric
