import A066023CurveOnePoleCount
import A066023CurveRealSpacing
import A066023Minimum

/-! Passage from a fixed finite cover by countable pieces to the bound on
the number of exceptional inputs. The geometric decomposition is a hypothesis. -/

namespace A066023.Parametric
open Polynomial Filter
noncomputable section

def curveCut (S : Set (ℕ × ℕ)) (N : ℕ) : Set (ℕ × ℕ) := {p ∈ S | p.1 ≤ N}

def TenthBound (S : Set (ℕ × ℕ)) : Prop :=
  (∀ N : ℕ, 1 ≤ N → (curveCut S N).Finite) ∧
  (fun N : ℕ => ((curveCut S N).ncard : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)^(1/10 : ℝ))

/-- A finite remainder, part of a one-pole parametrization, or a real
two-pole family with parameters of bounded height and integral difference norms. -/
def PolePiece (S : Set (ℕ × ℕ)) : Prop :=
  S.Finite ∨
  (∃ g f : ℚ[X], S ⊆ curveIntegerPairs g f) ∨
  ∃ (v : ℕ × ℕ → ℝ) (A B : ℝ), 1 ≤ A ∧ 0 < B ∧ Set.InjOn v S ∧
    (∀ p ∈ S, 1 ≤ A*p.1*|v p| ∧ |v p| ≤ A*p.1) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ k : ℤ, B*(v p-v q) * (B*((v p)⁻¹-(v q)⁻¹)) = k

def PoleCover (T : Set (ℕ × ℕ)) : Prop :=
  ∃ J : Set (Set (ℕ × ℕ)), J.Finite ∧ (∀ S ∈ J, PolePiece S) ∧ T ⊆ ⋃₀ J

theorem tenth_of_finite {S : Set (ℕ × ℕ)} (h : S.Finite) : TenthBound S := by
  refine ⟨fun _ _ => h.subset (fun _ hp => hp.1),
    Asymptotics.IsBigO.of_bound S.ncard ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have le : (curveCut S N).ncard ≤ S.ncard :=
    Set.ncard_le_ncard (fun _ hp => hp.1) h
  have ge : 1 ≤ (N : ℝ)^(1/10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans ge)]
  exact (Nat.cast_le.mpr le).trans (le_mul_of_one_le_right (by positivity) ge)

theorem tenth_of_subset {S T : Set (ℕ × ℕ)} (h : TenthBound T) (sub : S ⊆ T) :
    TenthBound S := by
  have cut (N : ℕ) : curveCut S N ⊆ curveCut T N :=
    fun _ hp => ⟨sub hp.1, hp.2⟩
  refine ⟨fun N hn => (h.1 N hn).subset (cut N),
    (Asymptotics.IsBigO.of_norm_eventuallyLE ?_).trans h.2⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (cut N) (h.1 N hN))

theorem tenth_of_union {S T : Set (ℕ × ℕ)} (hs : TenthBound S) (ht : TenthBound T) :
    TenthBound (S ∪ T) := by
  have eq (N : ℕ) : curveCut (S ∪ T) N = curveCut S N ∪ curveCut T N := by
    ext p
    simp only [curveCut, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  refine ⟨fun N hn => (eq N).symm ▸ (hs.1 N hn).union (ht.1 N hn),
    (Asymptotics.IsBigO.of_norm_le ?_).trans (hs.2.add ht.2)⟩
  intro N
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), eq]
  exact_mod_cast Set.ncard_union_le (curveCut S N) (curveCut T N)

theorem tenth_of_pole_piece {S : Set (ℕ × ℕ)} (h : PolePiece S) : TenthBound S := by
  rcases h with fin | ⟨g,f,sub⟩ | ⟨v,A,B,ha,hb,inj,bound,norm⟩
  · exact tenth_of_finite fin
  · exact tenth_of_subset
      ⟨fun N _ => curve_pairs_up_to_finite g f N, curve_one_pole_isBigO g f⟩ sub
  have hh := curve_two_pole_log (curveCut S) v ha hb
    (fun _ _ => inj.mono (fun _ hp => hp.1))
    (fun N _ p hp => by
      have le : A*p.1 ≤ A*N := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2)
        (zero_le_one.trans ha)
      obtain ⟨lo,hi⟩ := bound p hp.1
      exact ⟨lo.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _)), hi.trans le⟩)
    (fun _ _ p hp q hq => norm p hp.1 q hq.1)
  exact ⟨hh.1, curve_log_to_tenth hh.2⟩

/-- Overlaps are allowed. The same finite collection covers every cutoff. -/
theorem tenth_of_pole_cover {T : Set (ℕ × ℕ)} (h : PoleCover T) : TenthBound T := by
  obtain ⟨J, fin, pieces, sub⟩ := h
  refine tenth_of_subset ?_ sub
  clear sub T
  induction J, fin using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    exact tenth_of_finite Set.finite_empty
  | @insert a J _ _ ih =>
    rw [Set.sUnion_insert]
    exact tenth_of_union (tenth_of_pole_piece (pieces a (Set.mem_insert _ _)))
      (ih (fun s hs => pieces s (Set.mem_insert_of_mem _ hs)))

def curveIntermediate : Set (ℕ × ℕ) :=
  {p | 1 < p.1 ∧ p.1 < p.2 ∧ p.2 < p.1^3 ∧ p.1^7+1 ∣ p.2^7+1}

/-- The minimum is written out to avoid importing a conjecture as a theorem. -/
def curveExceptions (N : ℕ) : Set ℕ :=
  {n | 1 < n ∧ n ≤ N ∧
       sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} ≠ n^3}

theorem curve_exception_card_le (N : ℕ) :
    (curveExceptions N).ncard ≤ (curveCut curveIntermediate N).ncard := by
  have fin : (curveCut curveIntermediate N).Finite := by
    apply ((Set.finite_Iic N).prod (Set.finite_Iic (N^3))).subset
    rintro p ⟨hp, hn⟩
    exact ⟨hn, hp.2.2.1.le.trans (Nat.pow_le_pow_left hn 3)⟩
  have sub : curveExceptions N ⊆ Prod.fst '' curveCut curveIntermediate N := by
    rintro n ⟨hn, le, bad⟩
    by_contra no
    apply bad
    apply A066023.cube_of_gap hn
    intro m lo hi dvd
    exact no ⟨(n,m), ⟨⟨hn,lo,hi,dvd⟩,le⟩, rfl⟩
  exact (Set.ncard_le_ncard sub (fin.image Prod.fst)).trans (Set.ncard_image_le fin)

theorem curve_count_of_cover (cover : PoleCover curveIntermediate) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/10 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/10 : ℝ))) := by
  have bound := (tenth_of_pole_cover cover).2
  refine ⟨bound, (Asymptotics.IsBigO.of_norm_le ?_).trans bound⟩
  intro N
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (curve_exception_card_le N)

/-- The first argument expands the fixed-polynomial statement OnCurve. The
second is the geometric input still required for the global count. -/
theorem curve_count_of_fixed_locus
    (onCurve : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ n m : ℕ,
      (1 < n ∧ n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1) →
      MvPolynomial.aeval ![(n : ℚ), (m : ℚ)] Q = 0)
    (decompose : ∀ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 →
      PoleCover {p ∈ curveIntermediate | MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)] Q = 0}) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/10 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/10 : ℝ))) := by
  obtain ⟨Q,nz,h⟩ := onCurve
  obtain ⟨J,fin,parts,sub⟩ := decompose Q nz
  exact curve_count_of_cover ⟨J,fin,parts,fun p hp => sub ⟨hp,h p.1 p.2 hp⟩⟩

end
end A066023.Parametric
