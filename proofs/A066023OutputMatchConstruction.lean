import A066023OutputBudget

/-! Construction of the independent matched family. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

variable {d n : ℕ} {t : ℤ} {P : Bi} {V : Fin (numQ d) → Bi} {v : Vars d} {S : Finset ℕ}

def atY (y : ℝ) := eval₂RingHom (Int.castRingHom ℝ) y

theorem auxPoly_eval {L : ℕ} {u : Fin (numA d) → ℤ} (hu : ∀ i, (u i).natAbs ≤ L)
    {y : ℝ} (hy : |y| ≤ 1) : |atY y (auxPoly u)| ≤ (numA d:ℝ) * L := by
  rw [auxPoly,map_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i : Fin (numA d), (L:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [map_zsmul,zsmul_eq_mul,map_pow,show atY y X = y by simp [atY],abs_mul,abs_pow]
      have he : |(u i:ℝ)| ≤ L := by
        rw [← Int.cast_abs,← Int.natCast_natAbs]
        exact_mod_cast hu i
      exact (mul_le_mul he (pow_le_one₀ (abs_nonneg _) hy) (by positivity) (by positivity)).trans
        (by rw [mul_one])
    _ = _ := by simp

theorem decode_mass (hV : CycleFamily S (2*d) V)
    (hv : (layerMatrix P V).mulVec v = 0)
    (hb : ∀ j, (v j).natAbs ≤ boxBase d * height P^6) :
    mass (decode V v).1 ≤
      (level d+1)^2 * (numQ d * (boxBase d * height P^6 * columnBound d)) := by
  apply (decode_weight hV hv).mass_bound.trans
  apply Nat.mul_le_mul_left
  rw [decode_eq]
  have he : ∀ i, height (V i) ≤ columnBound d :=
    fun i => (height_le_mass _).trans (hV.2 i).2.1
  have hq := combination_height he (c := readQ v) (fun i => hb _)
  rw [Fintype.card_fin] at hq
  exact hq

theorem matching_real {a₀ a₁ : ℝ} {M H : ℕ} (hd : 0 < d)
    (hm : M ≤ (level d+1)^2 * (numQ d * (boxBase d * H^6 * columnBound d)))
    (h₀ : |a₀| ≤ (numA d:ℝ) * (boxBase d * (H:ℝ)^5))
    (h₁ : |a₁| ≤ (numA d:ℝ) * (boxBase d * (H:ℝ)^5)) :
    (M:ℝ) + 2 * (((d:ℝ)+1) * H) * (|a₀|+|a₁|) ≤ matchedBudget d H := by
  have h := (Nat.add_le_add_right hm _).trans (matching_budget hd H)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by positivity))).trans
  exact_mod_cast h

theorem decode_matched (hn : Candidate n t) (hd : 0 < d) (he : P.natDegree = d)
    (hV : CycleFamily S (2*d) V) (hv : (layerMatrix P V).mulVec v = 0)
    (hb : ∀ j, (v j).natAbs ≤ boxBase d * height P^6)
    (ha : ∀ j : Fin (numA d+numA d), (v (Fin.natAdd (numQ d) j)).natAbs ≤
      boxBase d * height P^5) :
    Matched n t P (decode V v).1 (wt P) (2*d) (matchedBudget d (height P)) := by
  let y := (t:ℝ)*(n:ℝ)⁻¹^2
  have hy : |y| ≤ 1 := (candidate_scale hn).2.2.2
  obtain ⟨h₀,h₁⟩ := decode_match he hv
  refine ⟨atY y (decode V v).2.1,atY y (decode V v).2.2,?_,?_,?_⟩
  · have h := congrArg (atY y) h₀
    rw [rhs₀,map_mul] at h
    simpa only [atY,coe_eval₂RingHom,slice_eval] using h
  · have h := congrArg (atY y) h₁
    rw [rhs₁,map_add,map_mul,map_mul] at h
    simpa only [atY,coe_eval₂RingHom,slice_eval] using h
  · rw [he]
    apply matching_real hd (decode_mass hV hv hb)
    · rw [decode_eq]
      simpa only [Nat.cast_mul,Nat.cast_pow] using
        auxPoly_eval (u := read₀ v) (fun i => ha (Fin.castAdd (numA d) i)) hy
    · rw [decode_eq]
      simpa only [Nat.cast_mul,Nat.cast_pow] using
        auxPoly_eval (u := read₁ v) (fun i => ha (Fin.natAdd (numA d) i)) hy

theorem build_matched (hn : Candidate n t) : BuildMatched n t := by
  intro P _ hd _ _ S hs hc
  obtain ⟨V,hV⟩ := cycle_family (by omega : 2 ≤ 2*P.natDegree) hs hc
  obtain ⟨x,hx,h⟩ := layer_solutions hd rfl hV
  refine ⟨wt P,_,weight_wt P,hx,?_⟩
  intro i
  obtain ⟨hv,hb,ha⟩ := h i
  exact ⟨decode_mem hV _,decode_weight hV hv,decode_degree hV rfl hv,
    decode_matched hn hd rfl hV hv hb ha⟩

end A066023.OutputDegree

