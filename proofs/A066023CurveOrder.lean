import A066023CurveNorm

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

section
variable {K : Type*} [Field K] [Algebra K L]

/-- A single polynomial of degree below six in the uniformizer
works for every conjugate simultaneously. -/
theorem curve_translate (P : K[X]) :
    ∃ Q : K[X], Q.natDegree < 6 ∧
      ∀ u : L, IsPrimitiveRoot u 7 → aeval u P = aeval (u-1) Q := by
  let B := sevenSum (X : K[X])
  have d : B.natDegree = 6 := by
    unfold B sevenSum
    compute_degree!
  have ne : B ≠ 1 := by intro e; rw [e,natDegree_one] at d; omega
  refine ⟨taylor 1 (P %ₘ B),?_,?_⟩
  · rw [natDegree_taylor,←d]
    have m : B.Monic := by
      rw [Monic,leadingCoeff,d]; norm_num [B,sevenSum,coeff_X_pow,coeff_X,coeff_one]
    exact natDegree_modByMonic_lt P m ne
  · intro u pu
    have zero : aeval u B = 0 := by
      have e := geometric u
      rw [pu.pow_eq_one,sub_self,mul_eq_zero] at e
      simpa [B,sevenSum] using e.resolve_left (sub_ne_zero.mpr (pu.ne_one (by decide)))
    rw [taylor_apply,aeval_comp,map_add,aeval_X,aeval_C,map_one,sub_add_cancel,
      aeval_modByMonic_eq_self_of_root zero]

variable (orders : ∀ u : L, IsPrimitiveRoot u 7 → ∀ q : K, q ≠ 0 →
  ∃ k : ℤ, ‖algebraMap K L q‖ = ‖u-1‖^(6*k))

include orders

private theorem term_order {u : L} (pu : IsPrimitiveRoot u 7) (P : K[X])
    (i : ℕ) (hi : i ∈ P.support) :
    ∃ k : ℤ, ‖algebraMap K L (P.coeff i) * (u-1)^i‖ = ‖u-1‖^(6*k+i) := by
  obtain ⟨k,hk⟩ := orders u pu _ (mem_support_iff.mp hi)
  refine ⟨k,?_⟩
  rw [norm_mul,norm_pow,hk,zpow_add₀ (curve_pi_pos pu).ne',zpow_natCast]

private theorem norm_sup_terms {u : L} (pu : IsPrimitiveRoot u 7)
    (P : K[X]) (small : P.natDegree < 6) (ne : P.support.Nonempty) :
    ‖aeval (u-1) P‖ =
      P.support.sup' ne fun i => ‖algebraMap K L (P.coeff i)‖ * ‖u-1‖^i := by
  have exp : aeval (u-1) P = ∑ i ∈ P.support, algebraMap K L (P.coeff i) * (u-1)^i := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp
  rw [exp,norm_sum_eq_sup'_of_pairwise_ne ne]
  · simp only [norm_mul,norm_pow]
  · intro i hi j hj diff e
    obtain ⟨a,ha⟩ := term_order orders pu P i hi
    obtain ⟨b,hb⟩ := term_order orders pu P j hj
    have he := zpow_right_injective₀ (curve_pi_pos pu) (curve_pi_small pu).ne
      (ha.symm.trans (e.trans hb))
    have di := le_natDegree_of_mem_supp i hi
    have dj := le_natDegree_of_mem_supp j hj
    omega

theorem curve_conjugate_norm_of_orders {u v : L} (pu : IsPrimitiveRoot u 7)
    (pv : IsPrimitiveRoot v 7) (P : K[X]) : ‖aeval u P‖ = ‖aeval v P‖ := by
  obtain ⟨Q,d,hQ⟩ := curve_translate P
  rw [hQ u pu,hQ v pv]
  by_cases eq : Q = 0
  · simp [eq]
  have ne := support_nonempty.mpr eq
  rw [norm_sup_terms orders pu Q d ne,norm_sup_terms orders pv Q d ne,curve_pi_eq pu pv]

end

theorem curve_conjugate_norm {u v : L} (pu : IsPrimitiveRoot u 7)
    (pv : IsPrimitiveRoot v 7) (P : ℚ[X]) : ‖aeval u P‖ = ‖aeval v P‖ :=
  curve_conjugate_norm_of_orders (fun _ => curve_rat_order) pu pv P

/-- Discreteness for elements of the global cyclotomic field, inside the
algebraic closure of the seven-adic field. -/
theorem curve_integer_order {u : L} (pu : IsPrimitiveRoot u 7)
    (P : ℚ[X]) (nz : aeval u P ≠ 0) :
    ∃ k : ℤ, ‖aeval u P‖ = ‖u-1‖^k := by
  obtain ⟨Q,d,hQ⟩ := curve_translate P
  rw [hQ u pu] at nz ⊢
  have ne : Q.support.Nonempty := support_nonempty.mpr (by intro e; simp [e] at nz)
  rw [norm_sup_terms (fun _ => curve_rat_order) pu Q d ne]
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' ne
    (fun i => ‖algebraMap ℚ L (Q.coeff i)‖ * ‖u-1‖^i)
  obtain ⟨k,hk⟩ := term_order (fun _ => curve_rat_order) pu Q i hi
  rw [norm_mul,norm_pow] at hk
  exact ⟨6*k+i,eq.trans hk⟩

/-- The translated coefficients are integral whenever the polynomial
value is integral. This forces the residue to come from the base field. -/
theorem curve_approx_rat {u : L} (pu : IsPrimitiveRoot u 7) (P : ℚ[X])
    (unit : ‖aeval u P‖ ≤ 1) :
    ∃ q : ℚ, ‖algebraMap ℚ L q‖ ≤ 1 ∧ ‖aeval u P - algebraMap ℚ L q‖ ≤ ‖u-1‖ := by
  obtain ⟨Q,d,hQ⟩ := curve_translate P
  rw [hQ u pu] at unit ⊢
  by_cases eq : Q = 0
  · exact ⟨0,by simp,by simp [eq]⟩
  have ne := support_nonempty.mpr eq
  rw [norm_sup_terms (fun _ => curve_rat_order) pu Q d ne] at unit
  have le (i : ℕ) : ‖algebraMap ℚ L (Q.coeff i)‖ ≤ 1 := by
    by_cases hi : i ∈ Q.support
    · obtain ⟨k,hk⟩ := curve_rat_order pu (Q.coeff i) (mem_support_iff.mp hi)
      have bound := (Finset.le_sup' (fun j => ‖algebraMap ℚ L (Q.coeff j)‖ * ‖u-1‖^j) hi).trans unit
      rw [hk,←zpow_natCast,←zpow_add₀ (curve_pi_pos pu).ne'] at bound
      have anti := zpow_right_strictAnti₀ (curve_pi_pos pu) (curve_pi_small pu)
      have nonneg : 0 ≤ 6*k+i := anti.le_iff_ge.mp (by simpa using bound)
      have := le_natDegree_of_mem_supp i hi
      rw [hk]
      simpa using anti.antitone (show (0:ℤ) ≤ 6*k by omega)
    · simp [notMem_support_iff.mp hi]
  refine ⟨Q.coeff 0,le 0,?_⟩
  rw [aeval_eq_sum_range' d,show (6:ℕ) = 5+1 by rfl,Finset.sum_range_succ']
  simp only [pow_zero,Algebra.smul_def,mul_one,add_sub_cancel_right]
  apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (le (i+1))).trans
    (pow_le_of_le_one (norm_nonneg _) (curve_pi_small pu).le (Nat.succ_ne_zero i))

end
end A066023.Parametric
