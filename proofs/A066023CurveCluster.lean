import A066023CurveInterpolation

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField

variable {g h : ℚ[X]} {u : L}

def centerGroup (D : SixGrid g h u) (δ : ℝ) (i : Fin 6) :=
  Finset.univ.filter (fun j => ‖D.t 0 j-D.t 0 i‖ ≤ δ)

theorem centerGroup_mem {D : SixGrid g h u} {δ : ℝ} {i j : Fin 6} :
    j ∈ centerGroup D δ i ↔ ‖D.t 0 j-D.t 0 i‖ ≤ δ := by simp [centerGroup]

private theorem group_le (pu : IsPrimitiveRoot u 7) (D : SixGrid g h u) (δ : ℝ)
    (i j : Fin 6) : (centerGroup D δ i).card ≤ (centerGroup D δ j).card := by
  obtain ⟨r,hr⟩ := exponent_transitive i j
  apply Finset.card_le_card_of_injOn (exponentMul r)
  · intro k hk
    apply centerGroup_mem.mpr
    rw [←hr,D.center,D.center,curve_isometry pu,←D.center,←D.center]
    exact centerGroup_mem.mp hk
  · exact fun _ _ _ _ => exponent_injective r _ _

theorem curve_group_size (pu : IsPrimitiveRoot u 7) (D : SixGrid g h u) {δ : ℝ}
    (i : Fin 6) (two : 2 ≤ (centerGroup D δ i).card) :
    (centerGroup D δ i).card = 2 ∨ (centerGroup D δ i).card = 3 ∨
      centerGroup D δ i = Finset.univ := by
  by_cases eq : centerGroup D δ i = Finset.univ
  · exact Or.inr (Or.inr eq)
  have missing : ∃ k, k ∉ centerGroup D δ i := by
    by_contra! all
    exact eq (Finset.eq_univ_of_forall all)
  obtain ⟨k,hk⟩ := missing
  have sep : Disjoint (centerGroup D δ i) (centerGroup D δ k) := by
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    have h2' := centerGroup_mem.mp h2
    rw [norm_sub_rev] at h2'
    exact hk (centerGroup_mem.mpr ((curve_ultra _ (D.t 0 j) _).trans
      (max_le h2' (centerGroup_mem.mp h1))))
  have sum := Finset.card_le_univ (centerGroup D δ i ∪ centerGroup D δ k)
  rw [Finset.card_union_of_disjoint sep,Fintype.card_fin] at sum
  have le := group_le pu D δ i k
  omega

/-- The open disk one valuation step larger than the minimum distance. -/
def enlargedRoots (s : Multiset L) (c : L) (δ πn : ℝ) :=
  s.filter (fun x => ‖x-c‖ * πn < δ)

private theorem curve_enlarged_sum (pu : IsPrimitiveRoot u 7) (D : SixGrid g h u)
    (δ : ℝ) {l : L} (lm : l ∈ ℚ⟮u⟯) (dl : ‖l‖ = δ) (pos : 0 < δ)
    (s : Multiset L) (i : Fin 6) :
    ∑ j, (enlargedRoots s (D.t 0 j) δ ‖u-1‖).card ≤ s.card * (centerGroup D δ i).card := by
  have pp := curve_pi_pos pu
  have gap (j k : Fin 6) (lt : ‖D.t 0 j-D.t 0 k‖ * ‖u-1‖ < δ) :
      j ∈ centerGroup D δ k := by
    apply centerGroup_mem.mpr
    by_contra! far
    have nz : 0 < ‖D.t 0 j-D.t 0 k‖ := pos.trans far
    have b := curve_field_gap pu (div_mem lm (sub_mem (D.rat 0 j) (D.rat 0 k)))
      (by rw [norm_div,dl,div_lt_iff₀ nz,one_mul]; exact far)
    rw [norm_div,dl,div_le_iff₀ nz,mul_comm] at b
    exact lt.not_ge b
  induction s using Multiset.induction_on with
  | empty => simp [enlargedRoots]
  | @cons x s ih =>
    let T := Finset.univ.filter (fun j => ‖x-D.t 0 j‖ * ‖u-1‖ < δ)
    have bound : T.card ≤ (centerGroup D δ i).card := by
      rcases T.eq_empty_or_nonempty with eq|⟨k,hk⟩
      · simp [eq]
      apply le_trans _ (group_le pu D δ k i)
      apply Finset.card_le_card
      intro j hj
      apply gap
      have a := (Finset.mem_filter.mp hj).2
      have b := (Finset.mem_filter.mp hk).2
      rw [norm_sub_rev] at a
      exact (mul_le_mul_of_nonneg_right (curve_ultra _ x _) pp.le).trans_lt
        (by rw [max_mul_of_nonneg _ _ pp.le]; exact max_lt a b)
    have add (j : Fin 6) : (enlargedRoots (x ::ₘ s) (D.t 0 j) δ ‖u-1‖).card =
        (enlargedRoots s (D.t 0 j) δ ‖u-1‖).card + if j ∈ T then 1 else 0 := by
      by_cases yes : ‖x-D.t 0 j‖ * ‖u-1‖ < δ <;> simp [T,enlargedRoots,yes]
    simp only [add,Finset.sum_add_distrib,Multiset.card_cons,add_mul,one_mul]
    apply Nat.add_le_add ih
    simpa [←Finset.sum_filter] using bound

structure CurveCluster (D : SixGrid g h u) (W : L[X]) where
  main : Fin 6
  scale : L
  field : scale ∈ ℚ⟮u⟯
  large : D.R < ‖scale‖
  minimum : ∀ i j, i ≠ j → ‖scale‖ ≤ ‖D.t 0 i-D.t 0 j‖
  size : 2 ≤ (centerGroup D ‖scale‖ main).card
  budget : 6 * (enlargedRoots W.roots (D.t 0 main) ‖scale‖ ‖u-1‖).card ≤
    17 * (centerGroup D ‖scale‖ main).card

theorem curve_cluster_exists (pu : IsPrimitiveRoot u 7) (D : SixGrid g h u)
    (W : L[X]) (small : W.natDegree ≤ 17) : Nonempty (CurveCluster D W) := by
  let T := Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 ≠ p.2)
  have non : T.Nonempty := ⟨(0,1),by simp [T]⟩
  obtain ⟨⟨a,b⟩,mem,least⟩ := Finset.exists_min_image T
    (fun p => ‖D.t 0 p.1 - D.t 0 p.2‖) non
  have ab : a ≠ b := (Finset.mem_filter.mp mem).2
  let l := D.t 0 a - D.t 0 b
  have lm := sub_mem (D.rat 0 a) (D.rat 0 b)
  have large : D.R < ‖l‖ := D.sep _ _ ab
  have pos := D.pos.trans large
  let N (i : Fin 6) := (enlargedRoots W.roots (D.t 0 i) ‖l‖ ‖u-1‖).card
  obtain ⟨i,_,ni⟩ := Finset.exists_min_image Finset.univ N Finset.univ_nonempty
  refine ⟨⟨i,l,lm,large,?_,?_,?_⟩⟩
  · exact fun j k ne => least (j,k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
  · apply le_trans _ (group_le pu D ‖l‖ b i)
    apply Finset.one_lt_card.mpr
    exact ⟨a,centerGroup_mem.mpr le_rfl,b,centerGroup_mem.mpr (by simp [pos.le]),ab⟩
  · have le := (Finset.sum_le_sum ni).trans
      (curve_enlarged_sum pu D ‖l‖ lm rfl pos W.roots i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at le
    exact le.trans (Nat.mul_le_mul_right _ ((card_roots' _).trans small))

end
end A066023.Parametric
