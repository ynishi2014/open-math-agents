import A066023CurveSieve

namespace A066023.CurveSieve
open Polynomial
noncomputable section

private def S : ℤ[X] := cyclotomic 7 ℤ
private def z : ℂ := Complex.exp (2*Real.pi*Complex.I/7)
private theorem primitive : IsPrimitiveRoot z 7 := Complex.isPrimitiveRoot_exp 7 (by decide)

private def specialize : ℤ[X] →+* ℂ := (aeval z).toRingHom

private theorem ker (f : ℤ[X]) : specialize f=0 ↔ S ∣ f := by
  have mon : S.Monic := cyclotomic.monic 7 ℤ
  have inj : Function.Injective (algebraMap ℤ ℚ) := FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [←map_dvd_map (algebraMap ℤ ℚ) inj mon]
  simp only [S,map_cyclotomic,cyclotomic_eq_minpoly_rat primitive (by decide)]
  constructor
  · intro h
    apply minpoly.dvd
    rwa [aeval_map_algebraMap]
  · rintro ⟨q,e⟩
    change aeval z f=0
    rw [←aeval_map_algebraMap ℚ,e,map_mul,minpoly.aeval,zero_mul]

private theorem exceptional_dvd (H : Polynomial ℤ[X]) (j : Fin 7) (zero : res H j=0) :
    S ∣ branch H j := by
  let g := branch H j
  let ι := algebraMap ℤ ℚ
  have inj : Function.Injective ι := FaithfulSMul.algebraMap_injective ℤ ℚ
  by_contra absent
  have nd : ¬ S.map ι ∣ g.map ι := fun d => absent ((map_dvd_map ι inj (cyclotomic.monic 7 ℤ)).mp d)
  have ir : Irreducible (S.map ι) := by rw [S,map_cyclotomic]; exact cyclotomic.irreducible_rat (by decide)
  have nz := resultant_ne_zero (S.map ι) (g.map ι) (ir.coprime_iff_not_dvd.mpr nd)
  apply nz
  have eq := resultant_map_map S g S.natDegree g.natDegree ι
  have evaluated : S.resultant g = 0 := zero
  simpa only [natDegree_map_eq_of_injective inj,evaluated,map_zero] using eq

private theorem exceptions_card (H : Polynomial ℤ[X]) (h : H.map specialize≠0) :
    (Finset.univ.filter fun j => res H j=0).card ≤ H.natDegree := by
  classical
  let E := Finset.univ.filter fun j => res H j=0
  let root (j : Fin 7) := -z^j.val
  have inj : Function.Injective root := by
    intro i j eq
    apply Fin.ext
    apply primitive.pow_inj i.isLt j.isLt
    exact neg_injective eq
  have subset : (E.image root).val ⊆ (H.map specialize).roots := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (show x∈E.image root from hx)
    have dd := exceptional_dvd H j (Finset.mem_filter.mp hj).2
    have van := (ker _).2 dd
    apply (mem_roots h).mpr
    rw [IsRoot,eval_map]
    have changeRoot : specialize (-(X:ℤ[X])^j.val)=root j := by
      change (aeval z) (-X^j.val)= -z^j.val
      simp
    rw [←changeRoot,eval₂_at_apply]
    exact van
  have count := card_le_degree_of_subset_roots subset
  rw [Finset.card_image_of_injective E inj] at count
  exact count.trans natDegree_map_le

private def Bounded (H : Polynomial ℤ[X]) : Prop := ∃ N : ℕ, ∀ n m : ℕ,
  1 < n → n < m → m < n^3 → n^7+1 ∣ m^7+1 → value H n m=0 → n≤N

private theorem regular_bound {H : Polynomial ℤ[X]} (degree : H.natDegree≤2)
    (nz : H.map specialize≠0) : Bounded H := by
  classical
  let E := Finset.univ.filter fun j => res H j=0
  have card : E.card≤2 := (exceptions_card H nz).trans degree
  have two : ∀ T : Finset (Fin 7), T.card≤2 → ∃ i j : Fin 7, ∀ l∈T, l=i ∨ l=j := by decide +kernel
  obtain ⟨i,j,cover⟩ := two E card
  refine ⟨_,fun n m hn lo hi hd eq => bounded_of_two_branches i j ?_ hn lo hi hd eq⟩
  intro l ai aj van
  exact (cover l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,van⟩)).elim ai aj

private theorem bound_by_coefficient (k d : ℕ) (H : Polynomial ℤ[X]) (degree : H.natDegree≤2)
    (ck : H.coeff k≠0) (sz : (H.coeff k).natDegree=d) : Bounded H := by
  induction d using Nat.strong_induction_on generalizing H with
  | h d ih =>
    by_cases spec : H.map specialize=0
    · have divide : C S ∣ H := by
        apply (C_dvd_iff_dvd_coeff S H).mpr
        intro i
        apply (ker _).mp
        have eq := congrArg (fun p : ℂ[X] => p.coeff i) spec
        simpa only [coeff_map,coeff_zero] using eq
      obtain ⟨J,fac⟩ := divide
      have S0 : S≠0 := cyclotomic_ne_zero 7 ℤ
      have co : H.coeff k=S*J.coeff k := by rw [fac,coeff_C_mul]
      have jnz : J.coeff k≠0 := fun h => ck (by rw [co,h,mul_zero])
      have degS : S.natDegree=6 := (natDegree_cyclotomic 7 ℤ).trans (by decide)
      have smaller : (J.coeff k).natDegree < d := by
        rw [co,natDegree_mul S0 jnz,degS] at sz
        omega
      rw [fac,natDegree_C_mul S0] at degree
      obtain ⟨N,hN⟩ := ih _ smaller J degree jnz rfl
      refine ⟨N,fun n m hn lo hi hd zero => hN n m hn lo hi hd ?_⟩
      have pval : (evalRingHom (-(n:ℤ))) S≠0 := by
        change (cyclotomic 7 ℤ).eval _≠0
        rw [phi_at]
        exact_mod_cast (show cycloValue n≠0 from (one_lt_cycloValue hn).ne_zero)
      rw [fac,value,Polynomial.map_mul,map_C,eval_mul,eval_C] at zero
      exact (mul_eq_zero.mp zero).resolve_left pval
    · exact regular_bound degree spec

/-- An implicit polynomial relation of degree at most two in the output gives
only finitely many counterexample inputs, with no restriction on its input degree. -/
theorem finite_implicit_quadratic (H : Polynomial ℤ[X]) (nz : H≠0) (degree : H.natDegree≤2) :
    {n : ℕ | 1 < n ∧ ∃ m : ℕ, n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1 ∧ value H n m=0}.Finite := by
  obtain ⟨N,hN⟩ := bound_by_coefficient H.natDegree _ H degree (leadingCoeff_ne_zero.mpr nz) rfl
  apply (Set.finite_Iic N).subset
  rintro n ⟨hn,m,lo,hi,hd,zero⟩
  exact hN n m hn lo hi hd zero

private def reflect : ℤ[X] →+* ℤ[X] := compRingHom (-X)

private theorem reflect_eval (p : ℤ[X]) (a : ℤ) : (reflect p).eval a=p.eval (-a) := by
  change (p.comp (-X)).eval a=_
  simp

/-- In the usual positive coordinates this applies to every nonzero fixed
equation H(n,m)=0 whose degree in m is at most two. -/
theorem finite_quadratic_equation (H : Polynomial ℤ[X]) (nz : H≠0) (degree : H.natDegree≤2) :
    {n : ℕ | 1 < n ∧ ∃ m : ℕ, n < m ∧ m < n^3 ∧ n^7+1 ∣ m^7+1 ∧
      (H.map (evalRingHom (n:ℤ))).eval (m:ℤ)=0}.Finite := by
  have invol : Function.LeftInverse reflect reflect := by
    intro p
    change (p.comp (-X)).comp (-X)=p
    simp [comp_assoc]
  have Jnz : H.map reflect≠0 := fun h => nz ((Polynomial.map_eq_zero_iff invol.injective).mp h)
  have finite := finite_implicit_quadratic (H.map reflect) Jnz (natDegree_map_le.trans degree)
  apply finite.subset
  rintro n ⟨hn,m,lo,hi,hd,zero⟩
  refine ⟨hn,m,lo,hi,hd,?_⟩
  rw [value,map_map]
  have eq : (evalRingHom (-(n:ℤ))).comp reflect=evalRingHom (n:ℤ) := by
    apply RingHom.ext
    intro f
    change (reflect f).eval (-(n:ℤ))=f.eval (n:ℤ)
    rw [reflect_eval,neg_neg]
  rwa [eq]

end
end A066023.CurveSieve
