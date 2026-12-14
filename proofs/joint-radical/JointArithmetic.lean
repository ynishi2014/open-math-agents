import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
import OAI.NumberTheory.Transcendence.Arith.Place.QBot
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Tauto

/-! The two marked lines over ℚ. All logarithms are natural. -/

noncomputable section
namespace A066023.Joint
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open NumberField

def point (n m : ℕ) : Fin 2 → ℚ := ![-(n : ℚ) ^ 7, -(m : ℚ) ^ 7]

def factors (n m : ℕ) : ℕ := n * m * (n ^ 7 + 1) * (m ^ 7 + 1)

def rad (D : ℕ) : ℕ := ∏ p ∈ D.primeFactors, p

theorem nat_abv (v : FinPlace ℚ) (a : ℕ) :
    v.abv (a : ℚ) = 1 ↔ ¬ v.resPrime.val ∣ a := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast, v.natCast_mem] using
    v.abv_eq_one_iff (a : 𝓞 ℚ)

theorem unmarked (v : FinPlace ℚ) (a : ℕ) :
    (v.abv (-(a : ℚ) ^ 7) = 1 ∧ v.abv (1 - -(a : ℚ) ^ 7) = 1) ↔
      ¬ v.resPrime.val ∣ a ∧ ¬ v.resPrime.val ∣ a ^ 7 + 1 := by
  have hp : v.resPrime.val ∣ a ^ 7 ↔ v.resPrime.val ∣ a :=
    ⟨v.resPrime.property.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  rw [map_neg_eq_map, sub_neg_eq_add, add_comm, ← Nat.cast_pow, ← Nat.cast_one (R := ℚ),
    ← Nat.cast_add, nat_abv, nat_abv, hp]

theorem local_term (v : FinPlace ℚ) (n m : ℕ) :
    (Place.fin v).weight * jointRad (point n m) (.fin v) =
      if v.resPrime.val ∣ factors n m then Real.log v.resPrime.val else 0 := by
  classical
  have hdeg := v.deg_one (by simp)
  have he : v.e = 1 := (mul_eq_one.mp hdeg).1
  have h : (∀ i, (Place.fin v).abv (point n m i) = 1 ∧
      (Place.fin v).abv (1 - point n m i) = 1) ↔ ¬ v.resPrime.val ∣ factors n m := by
    rw [Fin.forall_fin_two]
    simp only [Place.abv_fin, point, Matrix.cons_val_zero, Matrix.cons_val_one,
      unmarked, factors, v.resPrime.property.dvd_mul]
    tauto
  simp only [jointRad, h, step, Place.weight, Place.deg_fin, hdeg, he]
  split_ifs <;> simp_all

theorem height_entry {n : ℕ} (hn : 0 < n) :
    height (-(n : ℚ) ^ 7) = 7 * Real.log n := by
  have hl : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hn)
  have h := height_intCast ℚ (-((n ^ 7 : ℕ) : ℤ))
  simpa [norm_neg, Int.norm_natCast, max_eq_right hl, Real.log_pow] using h

theorem height_sum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∑ i, height (point n m i)) = 7 * (Real.log n + Real.log m) := by
  rw [Fin.sum_univ_two]
  change height (-(n : ℚ) ^ 7) + height (-(m : ℚ) ^ 7) = _
  rw [height_entry hn, height_entry hm, mul_add]

/-- Exactly one place over every rational prime, restricted to the support of D. -/
theorem mean_eq_log_rad {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Gauge.mean (jointRad (point n m)) = Real.log (rad (factors n m)) := by
  classical
  let D := factors n m
  have hD : D ≠ 0 := by unfold D factors; positivity
  let e : FinPlace ℚ ≃ Nat.Primes := Equiv.ofBijective FinPlace.resPrime
    ⟨FinPlace.resPrime_injective (by simp), FinPlace.resPrime_surjective⟩
  let w (p : ↥D.primeFactors) : FinPlace ℚ :=
    e.symm ⟨p.val, (Nat.mem_primeFactors.mp p.property).1⟩
  have hw (p : ↥D.primeFactors) : (w p).resPrime.val = p.val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hinj : Function.Injective w := by
    intro p q hpq
    exact Subtype.ext ((hw p).symm.trans (by rw [hpq, hw]))
  let f (v : Place ℚ) := v.weight * jointRad (point n m) v
  change (∑ᶠ v, f v) = Real.log (rad D)
  calc
    _ = ∑ᶠ v ∈ Set.range (Place.fin ∘ w), f v := by
      rw [finsum_mem_def]
      refine finsum_congr fun v => ?_
      by_cases hv : v ∈ Set.range (Place.fin ∘ w)
      · rw [Set.indicator_of_mem hv]
      rw [Set.indicator_of_notMem hv]
      cases v with
      | inf a => simp [f, jointRad, step]
      | fin a =>
        change (Place.fin a).weight * jointRad (point n m) (.fin a) = 0
        rw [local_term, ite_eq_right]
        intro hd
        let p : ↥D.primeFactors :=
          ⟨a.resPrime.val, a.resPrime.property.mem_primeFactors hd hD⟩
        have ha : w p = a := e.injective (Subtype.ext (hw p))
        exact hv ⟨p, congrArg Place.fin ha⟩
    _ = ∑ᶠ p, f (.fin (w p)) :=
      finsum_mem_range (fun _ _ h => hinj (Place.fin.inj h))
    _ = ∑ p : ↥D.primeFactors, Real.log (p.val : ℝ) := by
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [f]
      rw [local_term, hw, ite_eq_left (Nat.mem_primeFactors.mp p.property).2.1]
    _ = Real.log (rad D) := by
      unfold rad
      rw [Nat.cast_prod, Real.log_prod]
      · exact Finset.sum_attach D.primeFactors (fun p => Real.log (p : ℝ))
      · intro p hp
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

end A066023.Joint
