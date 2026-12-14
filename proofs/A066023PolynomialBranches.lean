import A066023PolynomialCubic
import A066023PolynomialFamilies
namespace A066023.Parametric
open Polynomial
open scoped IntermediateField
noncomputable section

private abbrev psi := sevenSum (X:ℚ[X])

/-- If any of the four high residues is absent above one primitive seventh
root, the pair is one of the four monomial solutions. -/
theorem classify_of_missing_label {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (sm : h.natDegree≤3*g.natDegree) (dv : g^7-1∣h^7-1)
    {z : ℂ} (pr : IsPrimitiveRoot z 7) {j : ℕ} (low : 3≤j) (high : j<7)
    (missing : ∀ t∈fiber g z, aeval t h≠z^j) : h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3 := by
  by_cases cubic : h.natDegree=3*g.natDegree
  · exact Or.inr (Or.inr (Or.inr (unity_of_cubic_degree pos cubic dv)))
  obtain ⟨P,dp,tp⟩ := trace_exists (k:=2) pos (h:=h) (by omega)
  obtain ⟨s,len,all,_,reverse,first,_⟩ := full_fiber_labels_at pr.pow_eq_one pr dv
  have absent : j∉s := by intro hit;obtain ⟨t,ht,eq⟩ := reverse j hit;exact missing t ht eq
  let δ : ℚ := (g.natDegree-P.eval 1)/7
  have degree : psi.natDegree=6 := by unfold psi sevenSum;compute_degree!
  have one : psi.eval 1=7 := by norm_num [psi,sevenSum]
  have atZ : aeval z psi=0 := by
    have eq := geometric z
    rw [pr.pow_eq_one,sub_self,mul_eq_zero] at eq
    simpa [psi,sevenSum] using eq.resolve_left (sub_ne_zero.mpr (pr.ne_one (by decide)))
  have id : P+C δ*psi=moments 1 s := by
    apply primitive_interpolate pr ((natDegree_add_le ..).trans (max_le (by omega) ((natDegree_C_mul_le ..).trans degree.le)))
      (moment_degree (by intro i hi;have := all i hi;omega))
    · simp only [eval_add,eval_mul,eval_C,one,moment_one,len,δ];ring
    · simp only [map_add,map_mul,atZ,mul_zero,add_zero];exact (tp z).symm.trans first
  have coeff : psi.coeff j=1 := by interval_cases j <;> norm_num [psi,sevenSum,coeff_X_pow,coeff_X,coeff_one]
  have c := congrArg (fun p : ℚ[X] => p.coeff j) id
  have co : (moments 1 s).coeff j=s.count j := by simpa using moment_coeff (by decide : 0<1) s j
  rw [coeff_add,coeff_C_mul,coeff,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),co,List.count_eq_zero.mpr absent] at c
  have atOne : P.eval 1=g.natDegree := by dsimp [δ] at c;linarith
  obtain ⟨rs,rlen,rall,labels,rf,_⟩ := fiber_labels_at (w:=1) (by norm_num) pr dv
  have ri : C (g.natDegree:ℚ)=moments 1 rs := by
    apply primitive_interpolate pr (by simp) (moment_degree (by intro i hi;have := rall i hi;omega))
    · simp [moment_one,rlen]
    · rw [←rf,tp,eval_at_one,atOne];simp
  have rcoeff := congrArg (fun q : ℚ[X] => q.coeff 0) ri
  have rc : (moments 1 rs).coeff 0=rs.count 0 := by simpa using moment_coeff (by decide : 0<1) rs 0
  rw [coeff_C_zero,rc,←rlen] at rcoeff
  have total : rs.count 0=rs.length := by exact_mod_cast rcoeff.symm
  have rationalOne (t : ℂ) (ht : t∈fiber g 1) : aeval t h=1 := by
    obtain ⟨i,hi,e⟩ := labels t ht
    rw [←List.count_eq_length.mp total i hi,pow_zero] at e
    exact e
  apply classify_unity_lift pos sm dv
  have dg : g-1∣g^7-1 := ⟨sevenSum g,geometric g |>.symm⟩
  have d : g-1∣(h-1)*sevenSum h := by rw [geometric];exact dg.trans dv
  apply IsCoprime.dvd_of_dvd_mul_right _ d
  apply coprime_of_disjoint_complex_roots
  intro t zero e
  have gu : aeval t g=1 := sub_eq_zero.mp (by simpa using zero)
  have member : t∈fiber g 1 := by
    apply mem_roots'.mpr
    refine ⟨?_,?_⟩
    · intro eq;have de := congrArg natDegree eq;rw [natDegree_sub_C,natDegree_map,natDegree_zero] at de;omega
    · simp [IsRoot,eval_map,aeval_def] at gu ⊢
      exact sub_eq_zero.mpr gu
  norm_num [sevenSum,rationalOne t member] at e

/-- At least one of the first three residues occurs if the degree is strictly subcubic. -/
private theorem low_residue_exists {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (sm : h.natDegree < 3*g.natDegree) (dv : g^7-1∣h^7-1) {z : ℂ} (pr : IsPrimitiveRoot z 7) :
    ∃ k : ℕ,k<3 ∧ ∃ t∈fiber g z,aeval t h=z^k := by
  by_contra! bad
  obtain ⟨P,dp,tp⟩ := trace_exists (k:=2) pos (h:=h) sm
  obtain ⟨s,len,all,_,back,first,_⟩ := full_fiber_labels_at pr.pow_eq_one pr dv
  obtain ⟨rs,rlen,rall,_,rf,_⟩ := fiber_labels_at (w:=1) (by norm_num) pr dv
  let δ : ℚ := (g.natDegree-P.eval 1)/7
  have degree : psi.natDegree=6 := by unfold psi sevenSum;compute_degree!
  have one : psi.eval 1=7 := by norm_num [psi,sevenSum]
  have atZ : aeval z psi=0 := by
    have eq := geometric z
    rw [pr.pow_eq_one,sub_self,mul_eq_zero] at eq
    simpa [psi,sevenSum] using eq.resolve_left (sub_ne_zero.mpr (pr.ne_one (by decide)))
  have interp (T : ℚ[X]) (deg : T.natDegree≤2) (s : List ℕ) (len : s.length=g.natDegree)
      (all : ∀ k∈s,k<7) (w : T.eval 1=P.eval 1) (v : aeval z T=aeval z (moments 1 s)) :
      T+C δ*psi=moments 1 s := by
    apply primitive_interpolate pr ((natDegree_add_le ..).trans (max_le (by omega) ((natDegree_C_mul_le ..).trans degree.le)))
      (moment_degree (by intro i hi;have := all i hi;omega))
    · simp only [eval_add,eval_mul,eval_C,one,moment_one,len,δ,w];ring
    · simp only [map_add,map_mul,atZ,mul_zero,add_zero];exact v
  have i1 := interp P dp s len all rfl ((tp z).symm.trans first)
  have i2 := interp (C (P.eval 1)) (by simp) rs rlen rall (by simp) (by rw [←rf,tp,eval_at_one];simp)
  have low (k : ℕ) (kk : k<3) : P.coeff k= -δ := by
    have miss : k∉s := by intro hit;obtain ⟨t,ht,e⟩ := back k hit;exact bad k kk t ht e
    have co : (moments 1 s).coeff k=s.count k := by simpa using moment_coeff (by decide : 0<1) s k
    have c := congrArg (fun p : ℚ[X] => p.coeff k) i1
    have cf : psi.coeff k=1 := by interval_cases k <;> norm_num [psi,sevenSum,coeff_X_pow,coeff_X,coeff_one]
    rw [coeff_add,coeff_C_mul,cf,co,List.count_eq_zero.mpr miss] at c
    push_cast at c;linarith
  have sum : P.eval 1= -3*δ := by
    rw [eval_eq_sum_range' (show P.natDegree<3 by omega)]
    simp [Finset.sum_range_succ,low 0 (by decide),low 1 (by decide),low 2 (by decide)]
    ring
  have c := congrArg (fun p : ℚ[X] => p.coeff 0) i2
  have co : (moments 1 rs).coeff 0=rs.count 0 := by simpa using moment_coeff (by decide : 0<1) rs 0
  have cf : psi.coeff 0=1 := by norm_num [psi,sevenSum,coeff_X_pow,coeff_X,coeff_one]
  rw [coeff_add,coeff_C_zero,coeff_C_mul,cf,co] at c
  have rpos : (0:ℚ)<g.natDegree := by exact_mod_cast pos
  have nneg := Nat.cast_nonneg (α:=ℚ) (rs.count 0)
  dsimp [δ] at c sum
  linarith

/-- A non-monomial polynomial solution of at most cubic degree needs at least
five distinct monic irreducible factors of Φ₇(g). Each selects its own residue. -/
theorem five_cyclotomic_factors {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (sm : h.natDegree≤3*g.natDegree) (dv : g^7-1∣h^7-1)
    (nontrivial : ¬(h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) :
    ∃ Q : Fin 5 → ℚ[X], Function.Injective Q ∧ ∀ i,(Q i).Monic ∧ Irreducible (Q i) ∧ Q i∣sevenSum g ∧ 6∣(Q i).natDegree := by
  classical
  let z := Complex.exp (2*Real.pi*Complex.I/7)
  have pr : IsPrimitiveRoot z 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have cubic : h.natDegree≠3*g.natDegree := fun e => nontrivial (Or.inr (Or.inr (Or.inr (unity_of_cubic_degree pos e dv))))
  obtain ⟨k,small,low⟩ := low_residue_exists pos (by omega) dv pr
  let label : Fin 5 → ℕ := ![k,3,4,5,6]
  have bound (i : Fin 5) : label i<7 := by fin_cases i <;> simp [label] <;> omega
  have distinct : Function.Injective label := by
    intro i j eq;fin_cases i <;> fin_cases j <;> simp_all [label] <;> omega
  have get (i : Fin 5) : ∃ t∈fiber g z,aeval t h=z^(label i) := by
    by_cases lt : 3≤label i
    · by_contra! bad
      exact nontrivial (classify_of_missing_label pos sm dv pr lt (bound i) bad)
    have e : label i=k := by fin_cases i <;> simp_all [label]
    rwa [e]
  choose t hit branch using get
  have gz (i : Fin 5) : aeval (t i) g=z := of_fiber (hit i)
  have vanish : sevenSum z=0 := by
    have e := geometric z;rw [pr.pow_eq_one,sub_self,mul_eq_zero] at e
    exact e.resolve_left (sub_ne_zero.mpr (pr.ne_one (by decide)))
  have nz : sevenSum g≠0 := by
    intro zero
    have e := sum_degree g
    rw [zero,natDegree_zero] at e;omega
  have atU (i : Fin 5) : aeval (t i) (sevenSum g)=0 := by simpa [sevenSum,gz i] using vanish
  have it (i : Fin 5) : IsIntegral ℚ (t i) := (show IsAlgebraic ℚ (t i) from ⟨sevenSum g,nz,atU i⟩).isIntegral
  let Q (i : Fin 5) := minpoly ℚ (t i)
  have multiple (i : Fin 5) : 6∣(Q i).natDegree := by
    let K := ℚ⟮t i⟯
    let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (it i)
    let t' : K := IntermediateField.AdjoinSimple.gen ℚ (t i)
    let y : K := aeval t' g
    have em : K.val y=z := ((aeval_algHom_apply K.val t' g).symm).trans (gz i)
    have mp := minpoly.algHom_eq K.val Subtype.val_injective y
    rw [em,←cyclotomic_eq_minpoly_rat pr (by decide)] at mp
    calc
      6 = (cyclotomic 7 ℚ).natDegree := by rw [natDegree_cyclotomic];decide
      _ = (minpoly ℚ y).natDegree := congrArg natDegree mp
      _ ∣ Module.finrank ℚ K := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R:=ℚ) y)
      _ = (Q i).natDegree := IntermediateField.adjoin.finrank (it i)
  have d (i : Fin 5) : Q i∣h-g^(label i) := minpoly.dvd ℚ _ (by simp [gz i,branch i])
  refine ⟨Q,?_,fun i => ⟨minpoly.monic (it i),minpoly.irreducible (it i),minpoly.dvd ℚ _ (atU i),multiple i⟩⟩
  intro i j same
  obtain ⟨v,ev⟩ := d i
  have zero : aeval (t j) (Q i)=0 := by rw [same];exact minpoly.aeval ℚ _
  have e := congrArg (aeval (t j)) ev
  simp only [map_sub,map_pow,map_mul,zero,zero_mul,gz j,branch j] at e
  have ex := pr.pow_inj (bound j) (bound i) (sub_eq_zero.mp e)
  exact distinct ex.symm
/-- An infinite counterexample family requires five different irreducible
factors of Φ₁₄(g) over ℚ, all of degree divisible by six. -/
theorem five_factors_of_infinite_parameters {g f : ℤ[X]} (pos : 0 < g.natDegree)
    (inf : (interiorParameters g f).Infinite) :
    ∃ Q : Fin 5 → ℚ[X], Function.Injective Q ∧ ∀ i,(Q i).Monic ∧ Irreducible (Q i) ∧
      Q i∣sevenSum (-(g.map (algebraMap ℤ ℚ))) ∧ 6∣(Q i).natDegree := by
  obtain ⟨degree,hit⟩ := bounds_of_infinite inf
  have tall : 0 < (g^7+1).natDegree := by rw [←C_1,natDegree_add_C,natDegree_pow];positivity
  have nonzero : g^7+1≠0 := by intro e;rw [e,natDegree_zero] at tall;omega
  have d := rational_dvd_of_infinite_eval nonzero hit
  simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one] at d
  let G := -(g.map (algebraMap ℤ ℚ))
  let H := -(f.map (algebraMap ℤ ℚ))
  have inj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have dg : G.natDegree=g.natDegree := by dsimp only [G];rw [natDegree_neg,natDegree_map_eq_of_injective inj]
  have df : H.natDegree=f.natDegree := by dsimp only [H];rw [natDegree_neg,natDegree_map_eq_of_injective inj]
  have dd : G^7-1∣H^7-1 := by obtain ⟨k,e⟩ := d;exact ⟨k,by dsimp [G,H];linear_combination -e⟩
  apply five_cyclotomic_factors (dg ▸ pos) (by simpa only [dg,df] using degree) dd
  intro forms
  apply inf
  apply finite_trivial
  rcases forms with e|e|e|e
  · left;apply Polynomial.map_injective _ inj;rw [Polynomial.map_neg,Polynomial.map_one];dsimp [H] at e;linear_combination -e
  · right;left;exact Polynomial.map_injective _ inj (neg_inj.mp e)
  · right;right;left;apply Polynomial.map_injective _ inj;rw [Polynomial.map_neg,Polynomial.map_pow];dsimp [G,H] at e;linear_combination -e
  · right;right;right;apply Polynomial.map_injective _ inj;rw [Polynomial.map_pow];dsimp [G,H] at e;linear_combination -e

end
end A066023.Parametric
