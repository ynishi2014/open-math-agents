import A066023DegreeSevenOrder

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u x : L} {A : ℚ[X]} {q : ℚ}

theorem curve_product_first_order {p : ℝ} (pos : 0 < p) (small : p < 1)
    (f : Fin 6 → L) (le : ∀ i, ‖f i‖ ≤ p) (s : Finset (Fin 6)) :
    ‖∑ i ∈ s, f i‖ ≤ p ∧ ‖(∏ i ∈ s, (1-f i)) - (1-∑ i ∈ s, f i)‖ < p := by
  induction s using Finset.induction_on with
  | empty => simp [pos,pos.le]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    refine ⟨(norm_add_le_max _ _).trans (max_le (le i) ih.1),?_⟩
    have fact (a b c : L) : (1-a)*b-(1-(a+c)) = (1-a)*(b-(1-c))+a*c := by ring
    rw [fact]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_mul,norm_mul,curve_norm_diff_lt ((le i).trans_lt (by rwa [norm_one])),
      norm_one,one_mul]
    exact max_lt ih.2 ((mul_le_mul (le i) ih.1 (norm_nonneg _) pos.le).trans_lt
      (mul_lt_of_lt_one_right pos small))

theorem degree_seven_small_sum (pu : IsPrimitiveRoot u 7) (mem : x ∈ ℚ⟮u⟯)
    (m : ℤ) (ord : ‖x‖ = ‖u-1‖^(6*m+1))
    (outside : ∀ i, ‖curveCenters A u i‖ < ‖x‖) :
    ‖(∏ i, (1-curveCenters A u i/x))-1‖ < ‖u-1‖ := by
  let c := curveCenters A u
  have pos : 0 < ‖x‖ := ord.symm ▸ zpow_pos (curve_pi_pos pu) _
  have le (i) : ‖c i/x‖ ≤ ‖u-1‖ := by
    apply curve_field_gap pu (div_mem (curve_centers_mem A i u) mem)
    rw [norm_div,div_lt_iff₀ pos,one_mul]
    exact outside i
  obtain ⟨lh,ap⟩ := curve_product_first_order (curve_pi_pos pu) (curve_pi_small pu)
    (fun i => c i/x) le Finset.univ
  have sm : ‖∑ i, c i/x‖ < ‖u-1‖ := by
    apply lt_of_le_of_ne lh
    intro eq
    rw [←Finset.sum_div,norm_div,div_eq_iff pos.ne',ord] at eq
    have order : ‖∑ i, c i‖ = ‖u-1‖^(6*m+2) := by
      rw [eq,show 6*m+2 = 6*m+1+1 by ring,zpow_add₀ (curve_pi_pos pu).ne' (6*m+1) 1,zpow_one,mul_comm]
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu 1)
    have fix : σ (∑ i, c i) = ∑ i, c i := by
      rw [map_sum]
      simp only [c,curve_centers_rotate pu A 1 σ su]
      exact Equiv.sum_comp (Equiv.ofBijective (exponentMul 1)
        ⟨fun _ _ => exponent_injective 1 _ _,Finite.surjective_of_injective
          (fun _ _ => exponent_injective 1 _ _)⟩) c
    have rot := curve_rotate_order pu (sum_mem (fun i _ => curve_centers_mem A i u))
      _ order 1 σ su iso
    have nz : (∑ i, c i) ≠ 0 := norm_pos_iff.mp (by rw [order]; exact zpow_pos (curve_pi_pos pu) _)
    rw [fix,div_self nz,zpow_add₀ (diskIndex_ne 1),curve_character_six,one_mul] at rot
    exact (by decide : diskIndex 1 ^ (2:ℤ) ≠ 1)
      (rot.unique ⟨1,by simp,by simp⟩)
  apply (curve_ultra _ (1-∑ i, c i/x) _).trans_lt
  exact max_lt ap (by simpa using sm)

theorem curve_no_double_frobenius (pu : IsPrimitiveRoot u 7) (mem : x ∈ ℚ⟮u⟯)
    (unit : ‖x‖ = 1) : ¬ ‖u+1-x^7‖ < ‖u-1‖ := by
  intro lt
  obtain ⟨a,h,_⟩ := curve_field_frobenius pu (x := curveInt x unit.le) mem
  have e : curveMod ((curveInt x unit.le)^7 - a.val) = 0 := by
    rw [map_sub,map_pow,map_natCast,h,sub_self]
  rw [curveMod_zero,map_sub,map_pow,curveInt_val,map_natCast,←curve_pi_norm pu] at e
  have near := (curve_ultra _ (x^7) (a.val:L)).trans_lt (max_lt lt
    (e.trans_lt (by
      rw [show (6:ℕ) = 5+1 from rfl,pow_succ]
      exact mul_lt_of_lt_one_left (curve_pi_pos pu)
        (pow_lt_one₀ (curve_pi_pos pu).le (curve_pi_small pu) (by decide)))))
  have ra : PrimeResidue (u+1) a.val :=
    ⟨a.val,by simp,by simpa using near.trans (curve_pi_small pu)⟩
  have two : PrimeResidue (u+1) 2 :=
    ⟨2,by norm_num,by rw [show u+1-((2:ℤ):L) = u-1 by push_cast; ring]; exact curve_pi_small pu⟩
  have av : a.val = 2 := (by decide : ∀ b : Fin 7, (b.val : F) = 2 → b.val = 2) a
    (ra.unique two)
  rw [av,show u+1-((2:ℕ):L) = u-1 by push_cast; ring] at near
  exact (lt_irrefl _ near)

theorem degree_seven_no_outer (pu : IsPrimitiveRoot u 7) (q0 : q ≠ 0)
    (mem : x ∈ ℚ⟮u⟯)
    (eq : u-1 = algebraMap ℚ L q * x * ∏ i, (x-curveCenters A u i))
    (out : ∀ i, ‖curveCenters A u i‖ < ‖x‖) : False := by
  obtain ⟨m,ord⟩ := degree_seven_central pu q0 mem eq
    (fun i => (curve_norm_diff_lt (out i)).symm.le) (fun i => (out i).le)
  let S := ∏ i, (1-curveCenters A u i/x)
  have sm : ‖S-1‖ < ‖u-1‖ := degree_seven_small_sum pu mem m ord out
  have sx : ‖S‖ = 1 := by
    simpa [max_eq_right (sm.trans (curve_pi_small pu)).le] using
      norm_add_eq_max_of_norm_ne_norm
        (show ‖S-1‖ ≠ ‖(1:L)‖ by rw [norm_one]; exact (sm.trans (curve_pi_small pu)).ne)
  have nx : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (out 0))
  have fac : u-1 = algebraMap ℚ L q * x^7 * S := by
    have prod : ∏ i, (x-curveCenters A u i) = x^6*S := by
      unfold S
      simp_rw [show ∀ t : L, x-t=x*(1-t/x) from fun t => by field_simp]
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [eq,prod]; ring
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu 1)
  change σ u = u^2 at su
  have mem' : σ x ∈ ℚ⟮u⟯ := by
    obtain ⟨P,hp⟩ := curve_member_polynomial pu mem
    rw [←hp,←aeval_algHom_apply,su]
    exact curve_centers_mem P 1 u
  have nz := norm_ne_zero_iff.mpr nx
  have unit : ‖σ x/x‖ = 1 := by rw [norm_div,iso,div_self nz]
  apply curve_no_double_frobenius pu (div_mem mem' mem) unit
  have ratio : u+1 = (σ x/x)^7 * (σ S/S) := by
    have se := congrArg σ fac
    rw [map_sub,map_one,su,map_mul,map_mul,σ.commutes,map_pow] at se
    have ne : u-1 ≠ 0 := sub_ne_zero.mpr (pu.ne_one (by decide))
    rw [show u+1 = (u^2-1)/(u-1) by field_simp; ring,se,fac,div_pow,←mul_div_mul_comm,
        mul_assoc,mul_assoc, mul_div_mul_left _ _ ((map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr q0)]
  rw [ratio,←mul_sub_one,norm_mul,norm_pow,unit,one_pow,one_mul,
    div_sub_one (norm_ne_zero_iff.mp (by rw [sx]; exact one_ne_zero)),norm_div,sx,div_one]
  apply (curve_ultra _ 1 _).trans_lt
  rw [←map_one σ,←map_sub,iso,map_one,norm_sub_rev (1:L) S,max_self]
  exact sm

end
end A066023.Parametric
