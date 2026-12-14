import A066023PolynomialLift
namespace A066023.Parametric
open Polynomial IntermediateField
open scoped IntermediateField
noncomputable section

/-- An algebraic input of rational degree at most five cannot map to a
nontrivial seventh root of unity under a rational polynomial. -/
private theorem one_of_small_degree {g f : ℚ[X]} (pos : 0<g.natDegree) (small : g.natDegree≤5)
    {t : ℂ} (root : aeval t g=1) (unity : (aeval t f)^7=1) : aeval t f=1 := by
  by_contra ne
  have gdeg : (g-1).natDegree=g.natDegree := by simpa using (natDegree_sub_C (p:=g) (a:=(1:ℚ)))
  have gn : g-1≠0 := by intro e;rw [e,natDegree_zero] at gdeg;omega
  have val : aeval t (g-1)=0 := by simp [root]
  have it : IsIntegral ℚ t := (show IsAlgebraic ℚ t from ⟨g-1,gn,val⟩).isIntegral
  let K := ℚ⟮t⟯
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional it
  let t' : K := IntermediateField.AdjoinSimple.gen ℚ t
  let y : K := aeval t' f
  have embed : (K.val y)=aeval t f := by exact (aeval_algHom_apply K.val t' f).symm
  have mp := minpoly.algHom_eq K.val Subtype.val_injective y
  rw [embed,←cyclotomic_eq_minpoly_rat (primitive_seven unity ne) (by decide)] at mp
  have lb := minpoly.natDegree_le (A:=ℚ) y
  have lower : (cyclotomic 7 ℚ).natDegree ≤ Module.finrank ℚ K := (congrArg natDegree mp).le.trans lb
  rw [natDegree_cyclotomic,show (7:ℕ).totient=6 by decide] at lower
  have rk : Module.finrank ℚ K=(minpoly ℚ t).natDegree := IntermediateField.adjoin.finrank it
  have ub := natDegree_le_of_dvd (minpoly.dvd ℚ t val) gn
  omega

theorem classify_unity_small_input {g f : ℚ[X]} (pos : 0<g.natDegree) (degree : g.natDegree≤5)
    (sm : f.natDegree≤3*g.natDegree) (div : g^7-1∣f^7-1) : f=1 ∨ f=g ∨ f=g^2 ∨ f=g^3 := by
  let F := f^6+f^5+f^4+f^3+f^2+f+1
  have split : (f-1)*F=f^7-1 := by dsimp [F];ring
  have dg : g-1∣g^7-1 := ⟨g^6+g^5+g^4+g^3+g^2+g+1,by ring⟩
  have d : g-1∣(f-1)*F := split ▸ dg.trans div
  apply classify_unity_lift pos sm div
  apply IsCoprime.dvd_of_dvd_mul_right _ d
  apply coprime_of_disjoint_complex_roots
  intro t zero eq
  have root := sub_eq_zero.mp (by simpa using zero : aeval t g-1=0)
  have ev := congrArg (aeval t) split
  simp only [map_mul,map_sub,map_one,map_pow,eq,mul_zero] at ev
  have pow : (aeval t f)^7=1 := sub_eq_zero.mp ev.symm
  have one := one_of_small_degree pos degree root pow
  norm_num [F,one] at eq

theorem classify_polynomial_small_input {g f : ℚ[X]} (pos : 0<g.natDegree) (degree : g.natDegree≤5)
    (sm : f.natDegree≤3*g.natDegree) (div : g^7+1∣f^7+1) : f= -1 ∨ f=g ∨ f= -g^2 ∨ f=g^3 := by
  have d : (-g)^7-1∣(-f)^7-1 := by
    obtain ⟨q,e⟩ := div;exact ⟨q,by linear_combination -e⟩
  rcases classify_unity_small_input (by simpa using pos) (by simpa using degree) (by simpa using sm) d with h|h|h|h
  · left;linear_combination -h
  · right;left;exact neg_inj.mp h
  · right;right;left;linear_combination -h
  · right;right;right;linear_combination -h
end
end A066023.Parametric
