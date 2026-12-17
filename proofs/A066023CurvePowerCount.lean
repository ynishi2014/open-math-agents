import A066023CurveCountCover

/-! Parameterized counting for one-pole and two-pole pieces.
The degree-ten classification is an explicit hypothesis, separate from
the fixed-locus theorem and the geometric decomposition. -/

namespace A066023.Parametric
open Polynomial Filter
noncomputable section

def DegreeTenClassification : Prop :=
  ∀ G H : ℚ[X], G.natDegree = 10 → H.natDegree ≤ 30 → G^7-1 ∣ H^7-1 →
    H = 1 ∨ H = G ∨ H = G^2 ∨ H = G^3

def DegreeFloor (d : ℕ) : Prop :=
  ∀ g f : ℚ[X], (curveIntegerPairs g f).Infinite → d ≤ g.natDegree

theorem eleven_of_ten (ten : DegreeTenClassification) : DegreeFloor 11 := by
  intro g f pts
  obtain ⟨⟨u,eq⟩,sm,lo⟩ := curve_one_pole_integer_pairs pts
  by_contra! small
  obtain ⟨p,one,rise,below,_,z,hg,hf⟩ := pts.nonempty
  obtain ⟨_,dv,bad⟩ := curve_one_pole_obstruction (g := g) (z := z) (by omega) sm eq
    (by rw [hg]; exact_mod_cast one) (by rw [hg,hf]; exact_mod_cast rise)
    (by rw [hg,hf]; exact_mod_cast below)
  exact bad (ten (-g) (-f) (by rw [natDegree_neg]; omega)
    (by rw [natDegree_neg]; omega) dv)

/-- The two bounds at infinity can be used simultaneously, even when the
leading coefficient is negative. The interval between them costs a constant. -/
theorem curve_parameter_power {d : ℕ} (hdp : 0 < d) {g : ℚ[X]} (deg : d ≤ g.natDegree) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (z : ℚ) (n N : ℕ), g.eval z = n → n ≤ N → 1 ≤ N →
        |(z : ℝ)| ≤ D * (N : ℝ)^(1/d : ℝ) := by
  have nz := ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega)
  have hd : (X^d : ℚ[X]).degree ≤ g.degree := by
    rw [degree_X_pow, degree_eq_natDegree nz]
    exact_mod_cast deg
  obtain ⟨a, ha, big⟩ := ((X^d : ℚ[X]).isBigO_atTop_of_degree_le g hd).exists_pos
  obtain ⟨b, hb, small⟩ := ((X^d : ℚ[X]).isBigO_atBot_of_degree_le g hd).exists_pos
  obtain ⟨u, hu⟩ := eventually_atTop.1 big.bound
  obtain ⟨l, hl⟩ := eventually_atBot.1 small.bound
  let D := max (max a b) (max 1 (max (u : ℝ) (-(l : ℝ))))
  have d1 : 1 ≤ D := le_max_of_le_right (le_max_left _ _)
  have dp : 0 ≤ D := zero_le_one.trans d1
  refine ⟨D, d1, ?_⟩
  intro z n N eq hn hN
  have root : 1 ≤ (N : ℝ)^(1/d : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  by_cases near : |(z : ℝ)| ≤ D
  · exact near.trans (le_mul_of_one_le_right dp root)
  have major : ‖(X^d : ℚ[X]).eval z‖ ≤ D * ‖g.eval z‖ := by
    by_cases right : u ≤ z
    · exact (hu z right).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left (le_max_left _ _)) (norm_nonneg _))
    have left : z ≤ l := by
      by_contra! opposite
      apply near
      have hz : (l : ℝ) < z := by exact_mod_cast opposite
      have hz' : (z : ℝ) < u := by exact_mod_cast lt_of_not_ge right
      have h1 : (u : ℝ) ≤ D :=
        le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      have h2 : -(l : ℝ) ≤ D :=
        le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      exact abs_le.mpr ⟨by linarith, hz'.le.trans h1⟩
    exact (hl z left).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_right _ _)) (norm_nonneg _))
  rw [eval_pow, eval_X, eq, norm_pow, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at major
  apply le_of_pow_le_pow_left₀ (n := d) (by omega) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  rw [one_div, inv_mul_cancel₀ (by positivity : (d : ℝ) ≠ 0), Real.rpow_one]
  exact major.trans (mul_le_mul (le_self_pow₀ d1 (by omega))
      (by exact_mod_cast hn) (by positivity) (by positivity))

theorem curve_count_power {d : ℕ} (hdp : 0 < d) {g : ℚ[X]} (deg : d ≤ g.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℚ[X]) (N : ℕ), 1 ≤ N →
      ((curvePairsUpTo g f N).ncard : ℝ) ≤ C * (N : ℝ)^(1/d : ℝ) := by
  obtain ⟨L, lp, den⟩ := curve_fixed_denominator (g := g) (by omega)
  obtain ⟨D, d1, bound⟩ := curve_parameter_power hdp deg
  have dl : 0 < (L : ℝ) := by exact_mod_cast lp
  have dp : 0 < D := zero_lt_one.trans_le d1
  refine ⟨2 * L * D + 1, by positivity, ?_⟩
  intro f N hN
  let R := (N : ℝ)^(1/d : ℝ)
  have r1 : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have rp : 0 < R := zero_lt_one.trans_le r1
  let xy (t : ℤ) := (g.eval ((t : ℚ)/L), f.eval ((t : ℚ)/L))
  refine (curve_lattice_count ((L : ℝ)*D*R) (by positivity) xy ?_).trans ?_
  · rintro p ⟨⟨_, _, _, _, z, hz, hf⟩, hn⟩
    obtain ⟨t, rfl⟩ := den z (p.1 : ℤ) (by simpa using hz)
    refine ⟨t, ?_, Prod.ext hz hf⟩
    have h := bound _ _ _ hz hn hN
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_div, abs_of_pos dl,
        div_le_iff₀ dl] at h
    exact h.trans_eq (by unfold R; ring)
  · change 2*((L : ℝ)*D*R)+1 ≤ (2*L*D+1)*R
    linarith

def PowerBound (d : ℕ) (S : Set (ℕ × ℕ)) : Prop :=
  (∀ N : ℕ, 1 ≤ N → (curveCut S N).Finite) ∧
  (fun N : ℕ => ((curveCut S N).ncard : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)^(1/d : ℝ))

theorem power_of_finite {d : ℕ} {S : Set (ℕ × ℕ)} (h : S.Finite) : PowerBound d S := by
  refine ⟨fun _ _ => h.subset (fun _ hp => hp.1),
    Asymptotics.IsBigO.of_bound S.ncard ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have le : (curveCut S N).ncard ≤ S.ncard :=
    Set.ncard_le_ncard (fun _ hp => hp.1) h
  have ge : 1 ≤ (N : ℝ)^(1/d : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans ge)]
  exact (Nat.cast_le.mpr le).trans (le_mul_of_one_le_right (by positivity) ge)

theorem power_of_subset {d : ℕ} {S T : Set (ℕ × ℕ)} (h : PowerBound d T) (sub : S ⊆ T) :
    PowerBound d S := by
  have cut (N : ℕ) : curveCut S N ⊆ curveCut T N :=
    fun _ hp => ⟨sub hp.1, hp.2⟩
  refine ⟨fun N hn => (h.1 N hn).subset (cut N),
    (Asymptotics.IsBigO.of_norm_eventuallyLE ?_).trans h.2⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (cut N) (h.1 N hN))

theorem power_of_union {d : ℕ} {S T : Set (ℕ × ℕ)} (hs : PowerBound d S) (ht : PowerBound d T) :
    PowerBound d (S ∪ T) := by
  have eq (N : ℕ) : curveCut (S ∪ T) N = curveCut S N ∪ curveCut T N := by
    ext p
    simp only [curveCut, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  refine ⟨fun N hn => (eq N).symm ▸ (hs.1 N hn).union (ht.1 N hn),
    (Asymptotics.IsBigO.of_norm_le ?_).trans (hs.2.add ht.2)⟩
  intro N
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), eq]
  exact_mod_cast Set.ncard_union_le (curveCut S N) (curveCut T N)

theorem power_of_pole_piece {d : ℕ} (pos : 0 < d) (lower : DegreeFloor d)
    {S : Set (ℕ × ℕ)} (h : PolePiece S) : PowerBound d S := by
  rcases h with fin | ⟨g,f,sub⟩ | ⟨v,A,B,ha,hb,inj,bound,norm⟩
  · exact power_of_finite fin
  · by_cases fin : (curveIntegerPairs g f).Finite
    · exact power_of_finite (fin.subset sub)
    obtain ⟨C, _, bound⟩ := curve_count_power pos (lower g f fin)
    refine power_of_subset ⟨fun N _ => curve_pairs_up_to_finite g f N,
      Asymptotics.IsBigO.of_bound C ?_⟩ sub
    filter_upwards [eventually_ge_atTop 1] with N hn
    change ‖((curvePairsUpTo g f N).ncard : ℝ)‖ ≤ C * ‖(N : ℝ)^(1/d : ℝ)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)^(1/d : ℝ))]
    exact bound f N hn
  have hh := curve_two_pole_log (curveCut S) v ha hb
    (fun _ _ => inj.mono (fun _ hp => hp.1))
    (fun N _ p hp => by
      have le : A*p.1 ≤ A*N := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2)
        (zero_le_one.trans ha)
      obtain ⟨lo,hi⟩ := bound p hp.1
      exact ⟨lo.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _)), hi.trans le⟩)
    (fun _ _ p hp q hq => norm p hp.1 q hq.1)
  exact ⟨hh.1, hh.2.trans ((isLittleO_log_rpow_atTop (r := 1/(d : ℝ))
    (by positivity)).isBigO.comp_tendsto tendsto_natCast_atTop_atTop)⟩

/-- Overlaps are allowed. The same finite collection covers every cutoff. -/
theorem power_of_pole_cover {d : ℕ} (pos : 0 < d) (lower : DegreeFloor d)
    {T : Set (ℕ × ℕ)} (h : PoleCover T) : PowerBound d T := by
  obtain ⟨J, fin, pieces, sub⟩ := h
  refine power_of_subset ?_ sub
  clear sub T
  induction J, fin using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    exact power_of_finite Set.finite_empty
  | @insert a J _ _ ih =>
    rw [Set.sUnion_insert]
    exact power_of_union (power_of_pole_piece pos lower (pieces a (Set.mem_insert _ _)))
      (ih (fun s hs => pieces s (Set.mem_insert_of_mem _ hs)))

theorem curve_eleventh_of_cover (ten : DegreeTenClassification) (cover : PoleCover curveIntermediate) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/11 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/11 : ℝ))) := by
  have bound := (power_of_pole_cover (by decide : 0 < 11) (eleven_of_ten ten) cover).2
  refine ⟨bound, (Asymptotics.IsBigO.of_norm_le ?_).trans bound⟩
  intro N
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (curve_exception_card_le N)

/-- The local degree-ten theorem, a fixed locus, and its geometric decomposition. -/
theorem curve_eleventh_of_fixed_locus (ten : DegreeTenClassification)
    (onCurve : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ n m : ℕ,
      (1 < n ∧ n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1) →
      MvPolynomial.aeval ![(n : ℚ), (m : ℚ)] Q = 0)
    (decompose : ∀ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 →
      PoleCover {p ∈ curveIntermediate | MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)] Q = 0}) :
    ((fun N : ℕ => ((curveCut curveIntermediate N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/11 : ℝ))) ∧
    ((fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/11 : ℝ))) := by
  obtain ⟨Q,nz,h⟩ := onCurve
  obtain ⟨J,fin,parts,sub⟩ := decompose Q nz
  exact curve_eleventh_of_cover ten ⟨J,fin,parts,fun p hp => sub ⟨hp,h p.1 p.2 hp⟩⟩

end
end A066023.Parametric
