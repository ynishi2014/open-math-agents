import A066023DegreeSevenOuter

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u x y : L} {A : ℚ[X]} {q : ℚ}

theorem curve_inner_injective (c : Fin 6 → L) (hx : ∀ i, ‖x‖ < ‖c i‖)
    (hy : ∀ i, ‖y‖ < ‖c i‖)
    (e : x * ∏ i, (x-c i) = y * ∏ i, (y-c i)) : x = y := by
  by_contra ne
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let P (z : L) (s : Finset (Fin 6)) := ∏ i ∈ s, (z-c i)
  have variation (s) : ‖x*(P x s-P y s)‖ < ‖(x-y)*P y s‖ := by
    induction s using Finset.induction_on with
    | empty => simpa [P] using pos
    | @insert i s hi ih =>
      have py : 0 < ‖P y s‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr
        (fun j _ => sub_ne_zero.mpr (fun h => (hy j).ne (congrArg norm h))))
      have ux : ‖x-c i‖ = ‖c i‖ := (norm_sub_rev _ _).trans (curve_norm_diff_lt (hx i))
      have uy : ‖y-c i‖ = ‖c i‖ := (norm_sub_rev _ _).trans (curve_norm_diff_lt (hy i))
      have eq (z) : P z (insert i s) = (z-c i)*P z s := Finset.prod_insert hi
      rw [eq,eq,show x*((x-c i)*P x s-(y-c i)*P y s) =
        (x-c i)*(x*(P x s-P y s))+x*((x-y)*P y s) by ring,
        mul_left_comm (x-y) (y-c i),norm_mul (y-c i),uy]
      apply (norm_add_le_max _ _).trans_lt
      rw [norm_mul,norm_mul x ((x-y)*P y s),ux]
      exact max_lt (mul_lt_mul_of_pos_left ih ((norm_nonneg _).trans_lt (hx i)))
        (mul_lt_mul_of_pos_right (hx i) (by rw [norm_mul]; exact mul_pos pos py))
  have h := variation Finset.univ
  change x*P x Finset.univ = y*P y Finset.univ at e
  rw [mul_sub,e,←sub_mul,norm_mul,norm_mul,norm_sub_rev y x] at h
  exact lt_irrefl _ h

theorem degree_seven_closest (pu : IsPrimitiveRoot u 7)
    (q0 : q ≠ 0) (mem : x ∈ ℚ⟮u⟯)
    (eq : u-1 = algebraMap ℚ L q * x * ∏ i, (x-curveCenters A u i))
    (rad : ∀ i, ‖curveCenters A u i‖ ≤ ‖x‖) :
    ∃ i, ‖x-curveCenters A u i‖ < ‖x‖ ∧
      ∀ j, j ≠ i → ‖x-curveCenters A u i‖ < ‖x-curveCenters A u j‖ := by
  let c := curveCenters A u
  obtain ⟨i,_,min⟩ := Finset.exists_min_image Finset.univ (fun j => ‖x-c j‖)
    Finset.univ_nonempty
  have least (j) : ‖x-c i‖ ≤ ‖x-c j‖ := min j (Finset.mem_univ _)
  have near : ‖x-c i‖ < ‖x‖ := by
    by_contra! h
    have far (j) := h.trans (least j)
    obtain ⟨m,ord⟩ := degree_seven_central pu q0 mem eq far rad
    exact degree_seven_no_outer pu q0 mem eq
      (fun j => lt_of_le_of_ne (rad j) (degree_seven_no_sphere pu mem m ord far j))
  obtain ⟨k,a,w,hk,hw,e⟩ := degree_seven_order_sum pu q0 mem eq
  refine ⟨i,near,?_⟩
  intro j ne
  apply lt_of_le_of_ne (least j)
  intro tie
  obtain ⟨r,hr⟩ := exponent_transitive i j
  have formula (l : Fin 6) (hl : ‖x-c i‖ = ‖x-c l‖) (t) :
      ‖x-c t‖ = max ‖x-c i‖ ‖c l-c t‖ := by
    apply le_antisymm (by rw [hl]; exact curve_ultra _ _ _)
    refine max_le (least t) ((curve_ultra _ x _).trans ?_)
    rw [norm_sub_rev (c l) x,←hl]; exact max_le (least t) le_rfl
  have per (t) : w (exponentMul r t) = w t := by
    apply zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
    change ‖u-1‖^(w (exponentMul r t)) = ‖u-1‖^(w t)
    have iso := curve_isometry pu A r i t
    rw [hr] at iso
    rw [←hw,←hw,formula j tie,formula i rfl t,iso]
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu r)
  have close : ‖σ x-x‖ < ‖x‖ := by
    apply (curve_ultra _ (c j) _).trans_lt
    rw [norm_sub_rev (c j) x,←tie,←hr]
    unfold c
    rw [←curve_centers_rotate pu A r σ su,←map_sub,iso]
    exact max_lt near near
  have pos : 0 < ‖x‖ := (norm_nonneg _).trans_lt near
  have rk : diskIndex r ^ k = 1 := by
    apply (curve_rotate_order pu mem k hk r σ su iso).unique
    refine ⟨1,by simp,?_⟩
    rw [Int.cast_one,div_sub_one (norm_pos_iff.mp pos),norm_div,div_lt_iff₀ pos,one_mul]
    exact close
  have one : diskIndex r = 1 := by
    calc diskIndex r = diskIndex r ^ (6*a+k+∑ i, w i) := by rw [e,zpow_one]
         _ = 1 := by rw [zpow_add₀ (diskIndex_ne r),zpow_add₀ (diskIndex_ne r),
                            curve_character_six,rk,curve_period_character _ _ per,one_mul,one_mul]
  exact ne (hr.symm.trans ((by decide : ∀ r i, diskIndex r = 1 → exponentMul r i = i) r i one))

theorem degree_seven_witness (pu : IsPrimitiveRoot u 7)
    (q0 : q ≠ 0) (b : Fin 4 → L) (inj : Function.Injective b)
    (fib : ∀ j, b j ∈ ℚ⟮u⟯ ∧
      u-1 = algebraMap ℚ L q * b j * ∏ i, (b j-curveCenters A u i)) :
    ∃ j i, (∀ l, ‖curveCenters A u l‖ = ‖b j‖) ∧
      ‖b j-curveCenters A u i‖ < ‖b j‖ ∧
      ∀ k, k ≠ i → ‖b j-curveCenters A u i‖ < ‖b j-curveCenters A u k‖ := by
  have same (i j) : ‖curveCenters A u i‖ = ‖curveCenters A u j‖ :=
    curve_conjugate_norm (curve_primitive_pow pu i) (curve_primitive_pow pu j) A
  have ex : ∃ j, ∀ i, ‖curveCenters A u i‖ ≤ ‖b j‖ := by
    by_contra! no
    have inner (j i) : ‖b j‖ < ‖curveCenters A u i‖ := by
      obtain ⟨l,hl⟩ := no j
      rwa [same i l]
    have eq := (fib 0).2.symm.trans (fib 1).2
    rw [mul_assoc,mul_assoc] at eq
    have e := curve_inner_injective _ (inner 0) (inner 1)
      (mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr q0) eq)
    exact (by decide : (0:Fin 4) ≠ 1) (inj e)
  obtain ⟨j,hj⟩ := ex
  obtain ⟨i,near,least⟩ := degree_seven_closest pu q0 (fib j).1 (fib j).2 hj
  refine ⟨j,i,fun l => ?_,near,least⟩
  rw [same l i]
  apply le_antisymm (hj i)
  exact le_of_not_gt (fun lt => near.ne (curve_norm_diff_lt lt))

theorem degree_seven_origin_bound
    (eq : u-1 = algebraMap ℚ L q * x * ∏ i, (x-curveCenters A u i))
    (same : ∀ l, ‖curveCenters A u l‖ = ‖x‖)
    (i : Fin 6) (near : ‖x-curveCenters A u i‖ < ‖x‖) :
    ‖u-1‖ ≤ ‖algebraMap ℚ L q * (x-curveCenters A u i) *
      ∏ l, ((x-curveCenters A u i)-curveCenters A u l)‖ := by
  let c := curveCenters A u
  let t := x-c i
  have bound (l) : ‖x-c l‖ ≤ ‖x‖ := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_neg]; exact (same l).le))
  have dist (l) : ‖t-c l‖ = ‖x‖ := (norm_sub_rev _ _).trans
    ((curve_norm_diff_lt (near.trans_eq (same l).symm)).trans (same l))
  let s := Finset.univ.erase i
  have subset : ∏ l ∈ s, ‖x-c l‖ ≤ ∏ l ∈ s, ‖t-c l‖ :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => (bound l).trans_eq (dist l).symm)
  rw [eq,norm_mul,norm_mul,norm_mul (algebraMap ℚ L q * t),norm_mul,norm_prod,norm_prod,
    ←Finset.mul_prod_erase _ (fun l => ‖x-c l‖) (Finset.mem_univ i),
    ←Finset.mul_prod_erase _ (fun l => ‖t-c l‖) (Finset.mem_univ i),dist i]
  calc
    _ = ‖algebraMap ℚ L q‖ * ‖t‖ * (‖x‖ * ∏ l ∈ s, ‖x-c l‖) := by unfold t c s; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left subset (norm_nonneg _))
      (by positivity)

end
end A066023.Parametric
