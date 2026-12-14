import A066023OutputLayers

/-! The fibre over F = s₇. Integer coefficient divisibility is detected
in the fraction field of the integral quotient by F. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

theorem mark_coeff (i j : ℕ) : (sPoly i).coeff j = if j < i then (-1:ℤ)^j else 0 := by
  have he (k : ℕ) : (-X : ℤ[X])^k = C ((-1:ℤ)^k) * X^k := by
    rw [neg_pow, map_pow, map_neg, map_one]
  simp only [sPoly, finsetSum_coeff, he, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp only [sum_ite_eq, mem_range]

theorem mark_degree {i : ℕ} (hi : 0 < i) : (sPoly i).natDegree = i-1 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [mark_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [mark_coeff, if_pos (by omega)]
    exact pow_ne_zero _ (by decide)

theorem F_monic : (sPoly 7).Monic := by
  change (sPoly 7).coeff (sPoly 7).natDegree = 1
  rw [mark_degree (by decide), mark_coeff]
  norm_num

theorem F_degree : (sPoly 7).natDegree = 6 := mark_degree (by decide)

theorem F_prime : Prime (sPoly 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he : sPoly 7 = algEquivAevalNegX (cyclotomic 7 ℤ) := by
    rw [algEquivAevalNegX_apply, cyclotomic_prime, map_sum]
    simp [sPoly]
  rw [irreducible_iff_prime.symm, he, MulEquiv.irreducible_iff]
  exact cyclotomic.irreducible (by decide)

instance fibreDomain : IsDomain (AdjoinRoot (sPoly 7)) := AdjoinRoot.isDomain_of_prime F_prime

abbrev Fibre := FractionRing (AdjoinRoot (sPoly 7))

def reduceF : ℤ[X] →+* Fibre :=
  (algebraMap _ Fibre).comp (AdjoinRoot.mk (sPoly 7))

theorem reduceF_zero (P : ℤ[X]) : reduceF P = 0 ↔ sPoly 7 ∣ P := by
  rw [reduceF, RingHom.comp_apply, map_eq_zero_iff _
    (IsFractionRing.injective (AdjoinRoot (sPoly 7)) Fibre), AdjoinRoot.mk_eq_zero]

theorem reduceF_short {P : ℤ[X]} (hp : P.natDegree < 6) (he : reduceF P = 0) : P = 0 := by
  by_contra h
  have hl := natDegree_le_of_dvd ((reduceF_zero P).mp he) h
  rw [F_degree] at hl
  omega

theorem reduced_eq {P Q : ℤ[X]} (hp : P.natDegree < 6) (hq : Q.natDegree < 6)
    (he : reduceF P = reduceF Q) : P = Q := by
  apply sub_eq_zero.mp
  exact reduceF_short (natDegree_sub_le _ _ |>.trans_lt (max_lt hp hq))
    (by rw [map_sub, he, sub_self])

theorem mark_short {i : ℕ} (hi : i < 7) : (sPoly i).natDegree < 6 := by
  by_cases h : i = 0
  · simp [sPoly,h]
  rw [mark_degree (by omega)]
  omega

theorem distinct_marks {i j : ℕ} (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
    reduceF (sPoly i) ≠ reduceF (sPoly j) := by
  intro h
  have he := reduced_eq (mark_short hi) (mark_short hj) h
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := congrArg (fun f : ℤ[X] => f.coeff i) he
    simp [mark_coeff, hij] at this
    exact (pow_ne_zero i (by decide : (-1:ℤ) ≠ 0)) this.symm
  · have := congrArg (fun f : ℤ[X] => f.coeff j) he
    simp [mark_coeff, hji] at this

theorem fibre_zero (P : Bi) : P.map reduceF = 0 ↔ C (sPoly 7) ∣ P := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [coeff_map, reduceF_zero]

end A066023.OutputDegree
