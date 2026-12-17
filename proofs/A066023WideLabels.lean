import A066023WideSparse

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u : L} {b : Fin 7 → L}

theorem wide_branch_output (pu : IsPrimitiveRoot u 7) (B : CurveBranch u b) (H : L[X])
    (j : ℕ) (f : Fin 7 → Fin 7) (h : ∀ a, H.eval (b a) = u^(f a).val-(u^a.val)^j)
    (bound : (curveOpen H.roots B.c ‖B.l‖).card ≤ 3) :
    ∃ Q : CurveO[X], ∀ a, curveIn (Q.eval (B.x a)) = (u-1)^2*u^(f a).val := by
  obtain ⟨i,free⟩ := curve_branch_free_point pu B H.roots bound
  obtain ⟨P,link⟩ := curve_branch_prod pu B.ne (B.x i) (B.coord i) (B.close i) H.roots free
  let n := (curveOpen H.roots B.c ‖B.l‖).card
  have hp : ‖H.eval (b i)‖ ≤ ‖u-1‖ := by
    rw [h]
    have le (n) : ‖u^n-1‖ ≤ ‖u-1‖ := by
      have e := (curve_residue_power pu n).le
      rwa [norm_div,div_le_iff₀ (curve_pi_pos pu),one_mul] at e
    rw [←pow_mul]
    apply (curve_ultra _ 1 _).trans
    exact max_le (le _) (by rw [norm_sub_rev]; exact le _)
  let k := (u-1)^2 * H.eval (b i)/(u-1)^n
  have kl : ‖k‖ ≤ 1 := by
    unfold k
    rw [norm_div,norm_mul,norm_pow,norm_pow,div_le_iff₀ (pow_pos (curve_pi_pos pu) _),one_mul]
    apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
    rw [←pow_succ]
    exact pow_le_pow_of_le_one (norm_nonneg _) (curve_pi_small pu).le bound
  have pl : ‖(u-1)^2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (curve_pi_small pu).le
  refine ⟨C (curveInt _ kl)*P+C (curveInt _ pl)*B.P^j,?_⟩
  intro a
  have eq := link (B.x a)
  rw [B.coord] at eq
  have rel : curveIn (P.eval (B.x a)) * H.eval (b i) = (u-1)^n * H.eval (b a) := by
    rw [(IsAlgClosed.splits H).eval_eq_prod_roots,(IsAlgClosed.splits H).eval_eq_prod_roots,
      mul_left_comm,eq,mul_left_comm]
  have nz : u-1 ≠ 0 := sub_ne_zero.mpr (pu.ne_one (by decide))
  rw [eval_add,eval_mul,eval_C,eval_mul,eval_C,eval_pow,map_add,map_mul,map_mul,map_pow,B.input,curveInt_val,curveInt_val]
  unfold k
  rw [div_mul_eq_mul_div,mul_assoc,mul_comm (H.eval (b i)),rel,h a,←mul_assoc,
    mul_right_comm _ _ (_-_),mul_div_cancel_right₀ _ (pow_ne_zero n nz)]
  ring

theorem wide_sparse_affine (pu : IsPrimitiveRoot u 7) (B : CurveBranch u b) (g h : ℚ[X]) (gt : ∀ a, aeval (b a) g = u^a.val) (j : ℕ)
    (f : Fin 7 → Fin 7) (lab : ∀ a, aeval (b a) h = u^(f a).val)
    (bound : (curveOpen ((h-g^j).map (algebraMap ℚ L)).roots B.c ‖B.l‖).card ≤ 3) :
    ∃ v : F, ∀ a, ((f a).val:F) = (f 0).val + v*a.val := by
  obtain ⟨Q,hQ⟩ := wide_branch_output pu B _ j f (by
    intro a; rw [eval_map_algebraMap,map_sub,map_pow,lab,gt]) bound
  exact curve_trace_affine pu B.pure B.P Q f B.input hQ


end
end A066023.Parametric
