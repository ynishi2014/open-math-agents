import A066023CurveDiskCompare

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

/-- With more points than extra roots, some open disk contains strictly
more of the points than extra roots. Radii need not be uniform. -/
theorem curve_open_surplus {I : Type} (y : I → L) (R : I → ℝ) (pos : ∀ i, 0 < R i)
    (T : Finset I) (s : Multiset L) (small : s.card < T.card) :
    ∃ i ∈ T, (curveOpen s (y i) (R i)).card <
      (T.filter (fun j => ‖y j-y i‖ < R i)).card := by
  induction T using Finset.strongInductionOn generalizing s with
  | _ T ih =>
    obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image T R
      (Finset.card_pos.mp (by omega))
    by_cases lt : (curveOpen s (y i) (R i)).card < (T.filter (fun j => ‖y j-y i‖ < R i)).card
    · exact ⟨i,hi,lt⟩
    let U := T.filter (fun j => ¬ ‖y j-y i‖ < R i)
    let t := s.filter (fun r => ¬ ‖r-y i‖ < R i)
    have strict : U ⊂ T :=
      ⟨Finset.filter_subset _ _,fun le => (Finset.mem_filter.mp (le hi)).2 (by simpa using pos i)⟩
    have less : t.card < U.card := by
      have card : (curveOpen s (y i) (R i)).card + t.card = s.card := by
        unfold t curveOpen; rw [←Multiset.card_add,Multiset.filter_add_not]
      have sub : (T.filter (fun j => ‖y j-y i‖ < R i)).card + U.card = T.card :=
        Finset.card_filter_add_card_filter_not ..
      omega
    obtain ⟨j,hj,more⟩ := ih U strict t less
    obtain ⟨mem,far⟩ := Finset.mem_filter.mp hj
    have eq : curveOpen t (y j) (R j) = curveOpen s (y j) (R j) := by
      unfold curveOpen t
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro x _
      refine ⟨fun h => h.1,fun h => ⟨h,fun near => far ?_⟩⟩
      rw [norm_sub_rev] at h
      exact (curve_ultra _ x _).trans_lt (max_lt (h.trans_le (maxi j mem)) near)
    rw [eq] at more
    exact ⟨j,mem,more.trans_le (Finset.card_le_card
      (Finset.filter_subset_filter (fun k => ‖y k-y j‖ < R j) strict.1))⟩

variable {g h : ℚ[X]} {u : L} (D : HigherData g h u)

abbrev HigherData.basePoly (_D : HigherData g h u) := g.map (algebraMap ℚ L)-1

theorem HigherData.base_ne : D.basePoly ≠ 0 := by
  intro z
  have d := congrArg natDegree z
  unfold basePoly at d
  rw [←C_1,natDegree_sub_C,natDegree_map,natDegree_zero] at d
  have := D.lo
  omega

theorem HigherData.shift_ne (t : L) : D.basePoly-C t ≠ 0 := by
  intro z
  have d := congrArg natDegree z
  unfold basePoly at d
  rw [natDegree_sub_C,←C_1,natDegree_sub_C,natDegree_map,natDegree_zero] at d
  have := D.lo
  omega

theorem curve_open_lower {P : L[X]} (nz : P ≠ 0) {I : Type} (t : I → L)
    (inj : Function.Injective t) (ev : ∀ i, P.eval (t i) = 0)
    (T : Finset I) (c : L) (R : ℝ) :
    (T.filter (fun i => ‖t i-c‖ < R)).card ≤ (curveOpen P.roots c R).card := by
  let V := T.filter (fun i => ‖t i-c‖ < R)
  have div : ∏ i ∈ V, (X-C (t i)) ∣ P :=
    Finset.prod_dvd_of_coprime (fun i _ j _ ne => pairwise_coprime_X_sub_C inj ne)
      (fun i _ => dvd_iff_isRoot.mpr (ev i))
  have le : V.val.map t ≤ P.roots := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots nz _).mp
    rw [Multiset.map_map]; exact div
  have eq : curveOpen (V.val.map t) c R = V.val.map t := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    exact (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
  have count := Multiset.card_le_card (Multiset.filter_le_filter
    (fun x => ‖x-c‖ < R) le)
  change (curveOpen (V.val.map t) c R).card ≤ _ at count
  rw [eq,Multiset.card_map] at count
  exact count

/-- A disk attaining the primitive height at a cyclotomic point.
No splitting field for the residual factor is required. -/
theorem HigherData.anchor :
    ∃ (i : Fin 6) (l : L) (_ : l ∈ ℚ⟮u⟯) (_ : l ≠ 0)
      (M : DiskModel D.basePoly (D.c i) l),
      ‖M.coeff‖ = ‖u-1‖ ∧ aeval (D.c i+l) g = u ∧
        ∀ j, ‖l‖ ≤ ‖D.c i+l-D.c j‖ := by
  obtain ⟨y,inj,pts⟩ := D.high u D.pu
  choose k mem least using fun a => Finset.exists_min_image Finset.univ
    (fun i => ‖y a-D.c i‖) Finset.univ_nonempty
  let R (a) := ‖y a-D.c (k a)‖
  have pos (a) : 0 < R a := by
    apply norm_pos_iff.mpr
    intro e
    have eq := congrArg (fun t => aeval t g) (sub_eq_zero.mp e)
    rw [(pts a).2.1,(D.center _).1] at eq
    exact D.pu.ne_one (by decide) eq
  have lb : D.extra.card < (Finset.univ : Finset (Fin 4)).card := by
    rw [D.extra_card,Finset.card_univ,Fintype.card_fin]; have := D.hi; omega
  obtain ⟨a,_,more⟩ := curve_open_surplus y R pos _ _ lb
  let c := D.c (k a)
  let l := y a-c
  have ln : l ≠ 0 := norm_pos_iff.mp (pos a)
  have lm : l ∈ ℚ⟮u⟯ := sub_mem (pts a).1 (curve_centers_mem _ _ _)
  obtain ⟨M⟩ := disk_models D.base_ne c l ln
  have eq : c+l = y a := by unfold l; abel
  refine ⟨k a,l,lm,ln,M,?_,by rw [eq]; exact (pts a).2.1,
    fun j => by rw [eq]; exact least a j (Finset.mem_univ _)⟩
  have value (j) : D.basePoly.eval (y j) = u-1 := by
    unfold basePoly; rw [eval_sub,eval_map_algebraMap,(pts j).2.1,eval_one]
  have one : c+l*curveIn 1 = y a := by rw [map_one,mul_one,eq]
  have le := M.bound 1
  rw [one,value] at le
  refine le_antisymm (le_of_not_gt ?_) le
  intro large
  have same := (M.small_shift large ln (D.shift_ne _)).2 1
  rw [one,D.roots] at same
  have none : curveOpen (Finset.univ.val.map D.c) (y a) ‖l‖ = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨mem,near⟩ := Multiset.mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp mem
    rw [norm_sub_rev] at near
    exact (least a j (Finset.mem_val.mp hj)).not_gt near
  rw [show curveOpen (Finset.univ.val.map D.c + D.extra) (y a) ‖l‖ =
      curveOpen (Finset.univ.val.map D.c) (y a) ‖l‖ + curveOpen D.extra (y a) ‖l‖
      from Multiset.filter_add ..,none,zero_add] at same
  have lower := curve_open_lower (D.shift_ne (u-1)) y inj
    (fun j => by rw [eval_sub,value,eval_C,sub_self]) Finset.univ (y a) ‖l‖
  exact more.not_ge (lower.trans_eq same)

end
end A066023.Parametric
