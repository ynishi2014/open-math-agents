import A066023SevenTriple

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

def SevenCluster.sixSet := Finset.univ.filter (fun i => some i ∈ B.group)

theorem SevenCluster.six_mem {i : Fin 6} : i ∈ B.sixSet ↔ some i ∈ B.group := by
  simp [SevenCluster.sixSet]

theorem SevenCluster.card_six (far : none ∉ B.group) : B.group.card = B.sixSet.card := by
  symm
  apply Finset.card_bij (fun i _ => some i)
  · exact fun _ hi => B.six_mem.mp hi
  · exact fun _ _ _ _ eq => Option.some.inj eq
  · rintro (_|j) hj
    · exact (far hj).elim
    exact ⟨j,B.six_mem.mpr hj,rfl⟩

theorem SevenGrid.same_radius (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7) (i j : Fin 6) :
    ‖D.t 0 (some i)-D.t 0 none‖ = ‖D.t 0 (some j)-D.t 0 none‖ := by
  rw [D.center,D.center,D.rational]
  have e := curve_conjugate_norm (curve_primitive_pow pu i) (curve_primitive_pow pu j)
    (D.A-C D.r)
  simpa only [map_sub,aeval_C,curveCenters] using e

def SevenGrid.orbitSet (D : SevenGrid g h u) (r : ℝ) (i : Fin 6) :=
  Finset.univ.filter (fun j => ‖D.t 0 (some j)-D.t 0 (some i)‖ ≤ r)

theorem SevenGrid.orbit_size (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7)
    (r : ℝ) (i j : Fin 6) : (D.orbitSet r i).card ≤ (D.orbitSet r j).card := by
  obtain ⟨k,hk⟩ := exponent_transitive i j
  apply Finset.card_le_card_of_injOn (exponentMul k)
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←hk,D.center,D.center,curve_isometry pu,←D.center,←D.center]
    exact (Finset.mem_filter.mp ha).2
  · exact fun _ _ _ _ => exponent_injective k _ _

theorem SevenGrid.orbit_bound (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7)
    (r : ℝ) (i : Fin 6) (proper : D.orbitSet r i ≠ Finset.univ) :
    (D.orbitSet r i).card ≤ 3 := by
  obtain ⟨k,hk⟩ := Set.not_subset.mp
    (show ¬ (Set.univ : Set (Fin 6)) ⊆ ↑(D.orbitSet r i) from fun h =>
      proper (Finset.eq_univ_of_forall (fun j => h (Set.mem_univ j))))
  have sep : Disjoint (D.orbitSet r i) (D.orbitSet r k) := by
    apply Finset.disjoint_left.mpr
    intro j hi hj
    have b := (Finset.mem_filter.mp hj).2
    rw [norm_sub_rev] at b
    exact hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (curve_ultra _ (D.t 0 (some j)) _).trans (max_le b (Finset.mem_filter.mp hi).2)⟩)
  have le := Finset.card_le_univ (D.orbitSet r i ∪ D.orbitSet r k)
  rw [Finset.card_union_of_disjoint sep,Fintype.card_fin] at le
  have := D.orbit_size pu r i k
  omega

theorem SevenGrid.orbit_lower (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7)
    {r : ℝ} (pos : 0 < r) (min : ∃ a b, a ≠ b ∧ ‖D.t 0 a-D.t 0 b‖ = r)
    (i : Fin 6) : 2 ≤ (D.orbitSet r i).card := by
  obtain ⟨a,b,ne,dist⟩ := min
  have from_rat (j : Fin 6) (e : ‖D.t 0 (some j)-D.t 0 none‖ = r) :
      2 ≤ (D.orbitSet r i).card := by
    have all : D.orbitSet r i = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro k
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(curve_ultra _ (D.t 0 none) _).trans ?_⟩
      rw [norm_sub_rev (D.t 0 none),D.same_radius pu i j,D.same_radius pu k j,e,max_self]
    simp [all]
  cases a <;> cases b
  · contradiction
  · rw [norm_sub_rev] at dist; exact from_rat _ dist
  · exact from_rat _ dist
  · rename_i a b
    apply le_trans _ (D.orbit_size pu r b i)
    apply Finset.one_lt_card.mpr
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dist.le⟩,b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using pos.le⟩,fun h => ne (congrArg some h)⟩

theorem SevenGrid.pick_group (D : SevenGrid g h u) (pu : IsPrimitiveRoot u 7)
    {s : Multiset L} (size : s.card ≤ 20) (rat : D.t 0 none ∈ s) :
    ∃ B : SevenCluster D,
      let n := (enlargedRoots s B.origin ‖B.scale‖ ‖u-1‖).card
      (B.sixSet = Finset.univ ∧ n ≤ 20) ∨
        (none ∉ B.group ∧ ((B.sixSet.card = 2 ∧ n ≤ 6) ∨ (B.sixSet.card = 3 ∧ n ≤ 9))) := by
  obtain ⟨l,lm,lg,least,pair⟩ := D.minimum_scale
  have lp := D.pos.trans lg
  let C₀ (i : Fin 6) : SevenCluster D :=
    ⟨_,D.center_mem (some i),l,lm,lg,least,some i,by simp [lp.le]⟩
  have sets (i) : (C₀ i).sixSet = D.orbitSet ‖l‖ i := by
    ext j
    rw [SevenCluster.six_mem,SevenCluster.mem]
    simp [SevenGrid.orbitSet,C₀]
  by_cases full : ∃ i, D.orbitSet ‖l‖ i = Finset.univ
  · obtain ⟨i,hi⟩ := full
    refine ⟨C₀ i,Or.inl ⟨(sets i).trans hi,?_⟩⟩
    exact (Multiset.card_le_card (Multiset.filter_le ..)).trans size
  push Not at full
  have far (i : Fin 6) : ‖l‖ < ‖D.t 0 none - D.t 0 (some i)‖ := by
    by_contra! small
    apply full i
    apply Finset.eq_univ_of_forall
    intro j
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(curve_ultra _ (D.t 0 none) _).trans ?_⟩
    rw [D.same_radius pu j i,norm_sub_rev (D.t 0 (some i)),max_self]
    exact small
  let t := s.erase (D.t 0 none)
  have lt : t.card ≤ 19 := by unfold t; rw [Multiset.card_erase_of_mem rat,Nat.pred_eq_sub_one]; omega
  have gap := D.gap pu lm lp
  have eq (i : Fin 6) : enlargedRoots s (D.t 0 (some i)) ‖l‖ ‖u-1‖ =
      enlargedRoots t (D.t 0 (some i)) ‖l‖ ‖u-1‖ := by
    have no : ¬ ‖D.t 0 none-D.t 0 (some i)‖ * ‖u-1‖ < ‖l‖ :=
      fun h => (far i).not_ge (gap _ _ h)
    have cons : s = D.t 0 none ::ₘ t := (Multiset.cons_erase rat).symm
    rw [cons]
    simp [enlargedRoots,no]
  by_contra no
  have many (i : Fin 6) (_ : i ∈ Finset.univ) :
      (D.orbitSet ‖l‖ i).card*10 ≤
      (enlargedRoots (t+t+t) (D.t 0 (some i)) ‖l‖ ‖u-1‖).card := by
    have upper := D.orbit_bound pu _ _ (full i)
    have lower := D.orbit_lower pu lp pair i
    have fail : ¬ ((D.orbitSet ‖l‖ i).card = 2 ∧
        (enlargedRoots t (D.t 0 (some i)) ‖l‖ ‖u-1‖).card ≤ 6 ∨
        (D.orbitSet ‖l‖ i).card = 3 ∧
        (enlargedRoots t (D.t 0 (some i)) ‖l‖ ‖u-1‖).card ≤ 9) := by
      intro yes
      apply no
      refine ⟨C₀ i,Or.inr ⟨fun h => (far i).not_ge ((C₀ i).mem.mp h),?_⟩⟩
      rw [sets]
      simpa only [C₀,eq] using yes
    simp only [enlargedRoots,Multiset.filter_add,Multiset.card_add] at fail ⊢
    omega
  have count := curve_partition_count (fun i => D.t 0 (some i)) ‖l‖ ‖u-1‖ lp.le
    (curve_pi_pos pu) (fun i j => gap _ _) 10 Finset.univ (t+t+t) many
  simp only [Finset.card_univ,Fintype.card_fin,Multiset.card_add] at count
  omega

end
end A066023.Parametric
