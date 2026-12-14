import A066023FiberLabels
namespace A066023.Parametric
open Polynomial
noncomputable section

def sevenSum {R : Type*} [CommRing R] (x : R) := x^6+x^5+x^4+x^3+x^2+x+1
theorem geometric {R : Type*} [CommRing R] (x : R) : (x-1)*sevenSum x=x^7-1 := by unfold sevenSum;ring

theorem sum_degree (g : ℚ[X]) : (sevenSum g).natDegree=6*g.natDegree := by
  have eq : sevenSum g=(sevenSum (X:ℚ[X])).comp g := by simp [sevenSum]
  rw [eq,natDegree_comp]
  have deg : (sevenSum (X:ℚ[X])).natDegree=6 := by unfold sevenSum;compute_degree!
  rw [deg]

/-- Over Q it suffices to test coprimality at all common complex zeros. -/
theorem coprime_of_disjoint_complex_roots {p q : ℚ[X]} (none : ∀ t : ℂ, aeval t p=0 → aeval t q≠0) :
    IsCoprime p q := by
  classical
  apply (gcd_isUnit_iff _ _).mp
  by_contra no
  let D := gcd p q
  have degree : (D.map toComplex).degree≠0 := by
    rw [degree_map];exact fun eq => no (isUnit_iff_degree_eq_zero.mpr eq)
  obtain ⟨t,root⟩ := IsAlgClosed.exists_root (D.map toComplex) degree
  have dr : aeval t D=0 := by simpa [aeval_def,IsRoot,eval_map] using root
  have each {f : ℚ[X]} (d : D∣f) : aeval t f=0 := by obtain ⟨k,rfl⟩ := d;simp [dr]
  exact none t (each (gcd_dvd_left ..)) (each (gcd_dvd_right ..))

theorem product_dvd {g f : ℚ[X]} (div : g^7-1∣f^7-1) :
    sevenSum g ∣ (f-1)*(f-g)*(f-g^2)*(f-g^3)*(f-g^4)*(f-g^5)*(f-g^6) := by
  have d : sevenSum g∣f^7-1 := (show sevenSum g∣g^7-1 by rw [←geometric];apply dvd_mul_left).trans div
  have db : sevenSum g∣(f-1)*(f-g)*(f-g^2)*(f-g^3)*(f-g^4)*(f-g^5)*(f-g^6)-(f^7-1) := by
    refine ⟨g^15*(f-1)+g^14*(1-f^2)+g^12*(f^3-f^2)+g^10*(f^3-f^2)+g^9*(-f^4+f^3)+g^8*(f^3-1)
      +g^7*(1-f^4)+g^6*(-f^4+f^3)+g^5*(f^5-f^4)+g^3*(f^5-f^4)+g*(f^5-1)-f^6+1,?_⟩
    unfold sevenSum;ring
  exact (dvd_sub_left d).mp db

theorem power_coprime {g f : ℚ[X]} (pos : 0<g.natDegree) {j : ℕ}
    (bad : ∀ z : ℂ, IsPrimitiveRoot z 7 → ∀ t∈fiber g z,aeval t f≠z^j) : IsCoprime (sevenSum g) (f-g^j) := by
  apply coprime_of_disjoint_complex_roots
  intro t hit
  let z := aeval t g
  have vanish : sevenSum z=0 := by simpa [sevenSum,z] using hit
  have pow : z^7=1 := by have eq := geometric z;rw [vanish,mul_zero] at eq;linear_combination -eq
  have ne : z≠1 := by intro eq;rw [eq] at vanish;norm_num [sevenSum] at vanish
  have member : t∈fiber g z := by
    apply mem_roots'.mpr
    refine ⟨?_,?_⟩
    · intro eq;have e := congrArg natDegree eq;rw [natDegree_sub_C,natDegree_map,natDegree_zero] at e;omega
    · simp [IsRoot,z,eval_map,aeval_def]
  simpa [z] using sub_ne_zero.mpr (bad z (primitive_seven pow ne) t member)

/-- Polynomial seventh-power divisibility on the integral shifted branch,
for any nonconstant rational input polynomial. -/
theorem classify_unity_lift {g f : ℚ[X]} (pos : 0<g.natDegree) (sm : f.natDegree≤3*g.natDegree)
    (div : g^7-1∣f^7-1) (lin : g-1∣f-1) : f=1 ∨ f=g ∨ f=g^2 ∨ f=g^3 := by
  obtain ⟨a,rest,choices⟩ := label_alternative pos sm div lin
  let U := sevenSum g
  have prod := product_dvd div
  have ud : U.natDegree=6*g.natDegree := sum_degree g
  by_cases az : a=0
  · rw [az,map_zero,zero_mul,sub_zero] at rest
    have cp (j : ℕ) (jl : 3≤j) (jh : j<7) : IsCoprime U (f-g^j) := by
      apply power_coprime pos
      intro z pr t mem eq
      obtain ⟨_,hs⟩ := (choices z pr).resolve_left (by simp [az])
      obtain ⟨k,hk,e⟩ := hs t mem
      have := pr.pow_inj (by omega : k<7) jh (e.symm.trans eq)
      omega
    have D := (cp 3 (by decide) (by decide)).mul_right (cp 4 (by decide) (by decide))
    have D := (D.mul_right (cp 5 (by decide) (by decide))).mul_right (cp 6 (by decide) (by decide))
    let H := (f-1)*(f-g)*(f-g^2)
    have du : U∣H := D.dvd_of_dvd_mul_right (by convert prod using 1 <;> dsimp [H,U] <;> ring)
    have dg : g-1∣f-g := by convert dvd_sub lin (dvd_refl (g-1)) using 1 <;> ring
    have dg2 : g-1∣f-g^2 := by
      have gg : g-1∣g^2-1 := ⟨g+1,by ring⟩
      convert dvd_sub lin gg using 1 <;> ring
    have d3 : (g-1)^3∣H := by simpa [H,pow_succ] using mul_dvd_mul (mul_dvd_mul lin dg) dg2
    have uc : IsCoprime U (g-1) := by
      apply coprime_of_disjoint_complex_roots
      intro t eq zero
      have v : aeval t g=1 := sub_eq_zero.mp (by simpa using zero)
      norm_num [U,sevenSum,v] at eq
    have dv := (uc.pow_right (n:=3)).mul_dvd du d3
    have gz : g-1≠0 := by intro eq;rw [sub_eq_zero.mp eq,natDegree_one] at pos;omega
    have u0 : U≠0 := by intro eq;rw [eq,natDegree_zero] at ud;omega
    have hz : H=0 := by
      by_contra nz
      have le := natDegree_le_of_dvd dv nz
      rw [natDegree_mul u0 (pow_ne_zero _ gz),ud,natDegree_pow,show (g-1).natDegree=g.natDegree by simpa using (natDegree_sub_C (p:=g) (a:=(1:ℚ)))] at le
      have d1 := natDegree_sub_le f 1
      have d2 := natDegree_sub_le f g
      have d4 := natDegree_sub_le f (g^2)
      rw [natDegree_one] at d1
      rw [natDegree_pow] at d4
      have prod1 := natDegree_mul_le (p:=f-1) (q:=f-g)
      have prod2 := natDegree_mul_le (p:=(f-1)*(f-g)) (q:=f-g^2)
      dsimp only [H] at le
      omega
    rcases mul_eq_zero.mp hz with e|e
    · rcases mul_eq_zero.mp e with e|e
      · exact Or.inl (sub_eq_zero.mp e)
      · exact Or.inr (Or.inl (sub_eq_zero.mp e))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp e)))
  · have cp (j : ℕ) (jh : j<7) (ne : j≠3) : IsCoprime U (f-g^j) := by
      apply power_coprime pos
      intro z pr t mem eq
      obtain ⟨_,hs⟩ := (choices z pr).resolve_right (fun e => az e.1)
      exact ne (pr.pow_inj jh (by decide : 3<7) (eq.symm.trans (hs t mem)))
    have c0 := (cp 0 (by decide) (by decide)).mul_right (cp 1 (by decide) (by decide))
    have c1 := (c0.mul_right (cp 2 (by decide) (by decide))).mul_right (cp 4 (by decide) (by decide))
    have c2 := (c1.mul_right (cp 5 (by decide) (by decide))).mul_right (cp 6 (by decide) (by decide))
    have d : U∣f-g^3 := c2.dvd_of_dvd_mul_right (by convert prod using 1 <;> ring)
    right;right;right
    by_contra ne
    have le := natDegree_le_of_dvd d (sub_ne_zero.mpr ne)
    have ub := natDegree_sub_le f (g^3)
    rw [natDegree_pow] at ub
    omega

theorem classify_polynomial_lift {g f : ℚ[X]} (pos : 0<g.natDegree) (sm : f.natDegree≤3*g.natDegree)
    (div : g^7+1∣f^7+1) (lin : g+1∣f+1) : f= -1 ∨ f=g ∨ f= -g^2 ∨ f=g^3 := by
  have D : (-g)^7-1∣(-f)^7-1 := by
    rw [show (-g)^7-1= -(g^7+1) by ring,show (-f)^7-1= -(f^7+1) by ring];obtain ⟨Q,hQ⟩ := div;exact ⟨Q,by rw [hQ];ring⟩
  have L : -g-1∣-f-1 := by
    rw [show -g-1= -(g+1) by ring,show -f-1= -(f+1) by ring];obtain ⟨Q,hQ⟩ := lin;exact ⟨Q,by rw [hQ];ring⟩
  rcases classify_unity_lift (by simpa using pos) (by simpa using sm) D L with h|h|h|h
  · left;linear_combination -h
  · right;left;exact neg_inj.mp h
  · right;right;left;linear_combination -h
  · right;right;right;linear_combination -h

end
end A066023.Parametric
