import A066023SevenBudget

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "J" => Option (Fin 6)
variable {g h : ℚ[X]} {u : L}
variable {D : SevenGrid g h u} (B : SevenCluster D)

theorem SevenCluster.slope_count (pu : IsPrimitiveRoot u 7) (v : ℕ) (hv : v < 7)
    (κ : J → CurveO) (one : ∀ i, curveRed (κ i) = 1)
    (aff : ∀ a i, aeval (D.t a i) h = curveIn (κ i) * (u^a.val)^v) :
    B.group.card*v ≤
      (enlargedRoots (h.map (algebraMap ℚ L)).roots B.origin ‖B.scale‖ ‖u-1‖).card := by
  by_contra! few
  have pos : 0 < B.group.card := Finset.card_pos.mpr ⟨_,B.main_mem⟩
  have small := few.trans (Nat.mul_lt_mul_of_pos_left hv pos)
  obtain ⟨μ,V,z,inj,_,grow,values,fact,_⟩ := B.output_rep pu
    (h.map (algebraMap ℚ L)) v κ (Finset.Subset.refl _) (fun i _ a => by rw [eval_map_algebraMap,aff]) small
  let P := (B.product+C μ).map curveRed
  have dp : (P^v).natDegree = B.group.card*v := by
    rw [natDegree_pow,(B.input_degrees μ).1,mul_comm]
  have low := (curve_growth_degrees pu grow).1.trans_lt few
  have ne : V.map curveRed - P^v ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,dp] at low
    exact lt_irrefl _ low
  have div (i) (hi : i ∈ B.group) :
      X^7-C (algebraMap F CurveResidue (z i)) ∣ V.map curveRed - P^v := by
    have d := curve_local_output curveRed (B.point_injective hi) (fact i hi).1
      (P := B.product+C μ) (V := V) (κ := κ i) (v := v) (fun a => congrFun (values i hi) a)
    rwa [one,C_1,one_mul] at d
  have large := seven_root_budget inj ne div
  have ub := large.trans (natDegree_sub_le ..)
  rw [dp,max_eq_right low.le] at ub
  exact (Nat.mul_lt_mul_of_pos_left hv pos).not_ge ub

theorem curve_partition_count {I : Type} (c : I → L) (R p : ℝ) (r0 : 0 ≤ R) (pos : 0 < p)
    (gap : ∀ i j, ‖c i-c j‖*p < R → ‖c i-c j‖ ≤ R)
    (v : ℕ) (T : Finset I) (s : Multiset L)
    (many : ∀ i ∈ T, (T.filter (fun j => ‖c j-c i‖ ≤ R)).card*v ≤
      (enlargedRoots s (c i) R p).card) : T.card*v ≤ s.card := by
  induction T using Finset.strongInductionOn generalizing s with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    let U := T.filter (fun j => ¬ ‖c j-c i‖ ≤ R)
    let t := s.filter (fun x => ¬ ‖x-c i‖*p < R)
    have strict : U ⊂ T :=
      ⟨Finset.filter_subset _ _,fun le => (Finset.mem_filter.mp (le hi)).2 (by simpa using r0)⟩
    have le : U.card*v ≤ t.card := by
      apply ih U strict
      intro j hj
      obtain ⟨jt,far⟩ := Finset.mem_filter.mp hj
      apply (Nat.mul_le_mul_right v (Finset.card_le_card
        (Finset.filter_subset_filter (fun k => ‖c k-c j‖ ≤ R) strict.1))).trans
      have eq : enlargedRoots t (c j) R p = enlargedRoots s (c j) R p := by
        unfold t enlargedRoots
        rw [Multiset.filter_filter]
        apply Multiset.filter_congr
        intro x _
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h,?_⟩
          intro near
          apply far
          apply gap
          rw [norm_sub_rev x (c j)] at h
          exact (mul_le_mul_of_nonneg_right (curve_ultra _ x _) pos.le).trans_lt
            (by rw [max_mul_of_nonneg _ _ pos.le]; exact max_lt h near)
      rw [eq]
      exact many j jt
    have count := Nat.add_le_add (many i hi) le
    unfold t U enlargedRoots at count
    rw [←Nat.add_mul,Finset.card_filter_add_card_filter_not,
      ←Multiset.card_add,Multiset.filter_add_not] at count
    exact count

theorem SevenGrid.minimum_scale (D : SevenGrid g h u) :
    ∃ l ∈ ℚ⟮u⟯, D.R < ‖l‖ ∧
      (∀ i j, i ≠ j → ‖l‖ ≤ ‖D.t 0 i-D.t 0 j‖) ∧
      ∃ a b : J, a ≠ b ∧ ‖D.t 0 a-D.t 0 b‖ = ‖l‖ := by
  let T := Finset.univ.filter (fun p : J × J => p.1 ≠ p.2)
  have non : T.Nonempty := ⟨(none,some 0),by simp [T]⟩
  obtain ⟨⟨a,b⟩,mem,least⟩ := Finset.exists_min_image T
    (fun p => ‖D.t 0 p.1 - D.t 0 p.2‖) non
  have ab : a ≠ b := (Finset.mem_filter.mp mem).2
  refine ⟨_,sub_mem (D.center_mem a) (D.center_mem b),D.sep a b ab,?_,a,b,ab,rfl⟩
  exact fun j k ne => least (j,k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)

theorem SevenGrid.gap (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7)
    {l : L} (lm : l ∈ ℚ⟮u⟯) (lp : 0 < ‖l‖) (i j : J)
    (lt : ‖D.t 0 i-D.t 0 j‖ * ‖u-1‖ < ‖l‖) :
    ‖D.t 0 i-D.t 0 j‖ ≤ ‖l‖ := by
  by_contra! far
  have nz := lp.trans far
  have e := curve_field_gap pu (div_mem lm (sub_mem (D.center_mem i) (D.center_mem j)))
    (by rw [norm_div,div_lt_iff₀ nz,one_mul]; exact far)
  rw [norm_div,div_le_iff₀ nz,mul_comm] at e
  exact lt.not_ge e

theorem SevenGrid.slope_le (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7)
    (v : ℕ) (hv : v < 7) (aff : ∀ a i, aeval (D.t a (some i)) h = u^(i.val+1)*(u^a.val)^v)
    (ext : ∀ a, aeval (D.t a none) h = (u^a.val)^v) :
    7*v ≤ h.natDegree := by
  obtain ⟨l,lm,large,least,_⟩ := D.minimum_scale
  let k (i : J) := i.elim (1 : CurveO) (fun s => curveRoot pu^(s.val+1))
  have red (i) : curveRed (k i) = 1 := by
    have one : curveRed (curveRoot pu) = 1 := by
      rw [←map_one curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub,map_one]
      exact curve_pi_small pu
    cases i <;> simp [k,one]
  have lab (a i) : aeval (D.t a i) h = curveIn (k i) * (u^a.val)^v := by
    cases i <;> simp [k,ext,aff,show (curveRoot pu : L) = u from rfl]
  let H := h.map (algebraMap ℚ L)
  have lp := D.pos.trans large
  have many (i : J) (_ : i ∈ Finset.univ) :=
    SevenCluster.slope_count
      (D := D) ⟨D.t 0 i,D.center_mem i,l,lm,large,least,i,by simp [lp.le]⟩ pu v hv k red lab
  have le := curve_partition_count (D.t 0) ‖l‖ ‖u-1‖ lp.le (curve_pi_pos pu)
    (D.gap pu lm lp) v Finset.univ H.roots many
  simpa [H] using le.trans (card_roots' _)

theorem degree_seven_low (deg : g.natDegree = 7)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    ∃ (D : SevenGrid g h u) (v : ℕ), v ≤ 2 ∧
      ∀ a i, aeval (D.t a (some i)) h = u^(i.val+1) * (u^a.val)^v := by
  obtain ⟨D,v,c,hv,hc,aff,ext⟩ := degree_seven_affine deg sm dv bad pu
  refine ⟨D,v,?_,aff⟩
  by_contra! hi
  have e := D.high_slope pu deg sm dv bad hi hv hc aff ext
  subst c
  have lb := D.slope_le pu v hv aff ext
  have strict := (curve_singletons (by omega) (by omega) sm dv bad).1
  omega

end
end A066023.Parametric
