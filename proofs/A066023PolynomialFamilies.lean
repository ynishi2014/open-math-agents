import A066023PolynomialSmall
import A066023PolynomialIntegral

namespace A066023.Parametric
open Polynomial
noncomputable section

private abbrev toRat := algebraMap ℤ ℚ

/-- Infinitely many integer specializations force polynomial divisibility over ℚ.
Clear the denominators of the Euclidean quotient. Its integral remainder is
a multiple of the divisor at each specialization, but eventually smaller. -/
theorem rational_dvd_of_infinite_eval {P Q : ℤ[X]} (q0 : Q ≠ 0)
    (inf : {x : ℤ | Q.eval x ∣ P.eval x}.Infinite) : Q.map toRat ∣ P.map toRat := by
  let p := P.map toRat
  let q := Q.map toRat
  have inj : Function.Injective toRat := Int.cast_injective
  have q0' : q ≠ 0 := fun z => q0 (Polynomial.map_injective toRat inj (by simpa only [Polynomial.map_zero] using z))
  let S := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (p / q)
  obtain ⟨b,hb,(s : S.map toRat = _)⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (p/q)
  have b0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at s
  let R := C b*P-Q*S
  have rem : R.map toRat = C (toRat b)*(p%q) := by
    dsimp only [R]
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,s]
    change C (toRat b)*p-q*(C (toRat b)*(p/q))=_
    linear_combination C (toRat b)*(EuclideanDomain.div_add_mod p q).symm
  have small : R.degree < Q.degree := by
    rw [←degree_map_eq_of_injective inj (p:=R),←degree_map_eq_of_injective inj (p:=Q),rem]
    rw [degree_C_mul (show toRat b ≠ 0 from fun e => b0 (inj (by simpa using e)))]
    exact degree_mod_lt p q0'
  have zero : R=0 := by
    apply eq_zero_of_infinite_isRoot
    refine (inf.sdiff (finite_abs_eval_le_of_degree_lt small)).mono ?_
    intro x hx
    simp only [Set.mem_sdiff,Set.mem_ofPred_eq,not_le] at hx
    have div : Q.eval x ∣ R.eval x := by
      dsimp only [R];rw [eval_sub,eval_mul,eval_mul,eval_C]
      exact dvd_sub (dvd_mul_of_dvd_right hx.1 _) (dvd_mul_right ..)
    exact Int.eq_zero_of_abs_lt_dvd ((abs_dvd ..).mpr div) hx.2
  rw [zero,Polynomial.map_zero,zero_eq_mul] at rem
  have rz := rem.resolve_left (C_ne_zero.mpr (fun e => b0 (inj (by simpa using e))))
  exact (EuclideanDomain.mod_eq_zero.mp rz)

/-- The possible positive integer counterexamples along a polynomial parameter. -/
def interiorParameters (g f : ℤ[X]) : Set ℤ :=
  {x | 1 < g.eval x ∧ g.eval x < f.eval x ∧ f.eval x < (g.eval x)^3 ∧
    (g.eval x)^7+1 ∣ (f.eval x)^7+1}

theorem finite_trivial {g f : ℤ[X]} (form : f= -1 ∨ f=g ∨ f= -g^2 ∨ f=g^3) :
    (interiorParameters g f).Finite := by
  have empty : interiorParameters g f = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x ⟨pos,lo,hi,_⟩
    rcases form with h|h|h|h
    all_goals rw [h] at lo hi
    all_goals try simp only [eval_neg,eval_one,eval_pow] at lo hi
    all_goals nlinarith [sq_nonneg (g.eval x)]
  rw [empty];exact Set.finite_empty

theorem bounds_of_infinite {g f : ℤ[X]} (h : (interiorParameters g f).Infinite) :
    f.natDegree ≤ 3*g.natDegree ∧ {x : ℤ | (g^7+1).eval x ∣ (f^7+1).eval x}.Infinite := by
  constructor
  · by_contra! high
    have fn : f≠0 := by intro z;simp [z] at high
    have deg : (g^3).degree < f.degree := by
      apply degree_lt_degree
      rw [natDegree_pow]
      omega
    apply h
    apply (finite_abs_eval_le_of_degree_lt deg).subset
    intro x ⟨pos,lo,hi,_⟩
    change |f.eval x| ≤ |(g^3).eval x|
    rw [eval_pow,abs_of_pos (by omega),abs_of_pos (by positivity)]
    omega
  · apply h.mono
    intro x hx
    obtain ⟨_,_,_,d⟩ := hx
    simpa only [Set.mem_ofPred_eq,eval_add,eval_pow,eval_one] using d

/-- No monic integer polynomial input gives an infinite polynomial family of
counterexamples, in any degree, with no degree restriction on the output. -/
theorem finite_monic_polynomial_parameters {g f : ℤ[X]} (pos : 0 < g.natDegree) (mg : g.Monic) :
    (interiorParameters g f).Finite := by
  by_contra inf
  obtain ⟨degree,hit⟩ := bounds_of_infinite inf
  have monic : (g^7+1).Monic := (mg.pow 7).add_of_left (by
    rw [degree_one];apply natDegree_pos_iff_degree_pos.mp;rw [natDegree_pow];positivity)
  exact inf (finite_trivial (classify_integral_good_reduction pos degree (dvd_of_infinite_eval_dvd_eval monic hit)
    (Or.inl (by rw [mg.leadingCoeff];decide))))

/-- For integer polynomial inputs of degrees one through five the leading
coefficient is arbitrary. The output is any fixed integer polynomial. -/
theorem finite_small_polynomial_parameters {g f : ℤ[X]} (pos : 0 < g.natDegree) (sm : g.natDegree ≤ 5) :
    (interiorParameters g f).Finite := by
  by_contra inf
  obtain ⟨degree,hit⟩ := bounds_of_infinite inf
  have tall : 0<(g^7+1).natDegree := by rw [←C_1,natDegree_add_C,natDegree_pow];positivity
  have nonzero : g^7+1 ≠ 0 := by intro e;rw [e,natDegree_zero] at tall;omega
  have div := rational_dvd_of_infinite_eval nonzero hit
  simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one] at div
  have inj : Function.Injective toRat := Int.cast_injective
  have gdeg := natDegree_map_eq_of_injective inj g
  have fdeg := natDegree_map_eq_of_injective inj f
  have res := classify_polynomial_small_input (gdeg ▸ pos) (gdeg ▸ sm) (by simpa only [gdeg,fdeg] using degree) div
  have ii := Polynomial.map_injective toRat inj
  apply inf;apply finite_trivial
  rcases res with e|e|e|e
  · left;apply ii;simpa using e
  · exact Or.inr (Or.inl (ii e))
  · right;right;left;apply ii;simpa using e
  · right;right;right;apply ii;simpa using e
end
end A066023.Parametric
