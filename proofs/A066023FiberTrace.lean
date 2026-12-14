import Mathlib
namespace A066023.Parametric
open Polynomial
noncomputable section

private def rootProd (s : List ℂ) : ℂ[X] := (s.map fun x => X-C x).prod

private theorem rootProd_data (s : List ℂ) :
    (rootProd s).Monic ∧ (rootProd s).natDegree=s.length := by
  induction s with
  | nil => simp [rootProd]
  | cons a s ih =>
    change ((X-C a)*rootProd s).Monic ∧ ((X-C a)*rootProd s).natDegree=s.length+1
    exact ⟨(monic_X_sub_C a).mul ih.1,by rw [natDegree_mul (X_sub_C_ne_zero _) ih.1.ne_zero,natDegree_X_sub_C,ih.2];omega⟩

private theorem residue_witness (s : List ℂ) (h : ℂ[X]) :
    ∃ R : ℂ[X], rootProd s∣h*(rootProd s).derivative-R ∧
      (∀ i, s.length ≤ i → R.coeff i=0) ∧ R.coeff (s.length-1)=(s.map h.eval).sum := by
  induction s with
  | nil => exact ⟨0,by simp [rootProd],by simp,by simp⟩
  | cons a s ih =>
    obtain ⟨R,⟨q,hq⟩,small,top⟩ := ih
    let P := rootProd s
    have data := rootProd_data s
    obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show (h-C (h.eval a)).IsRoot a by simp [IsRoot])
    have fp : rootProd (a::s)=(X-C a)*P := rfl
    refine ⟨C (h.eval a)*P+(X-C a)*R,?_,?_,?_⟩
    · rw [fp,derivative_mul,derivative_X_sub_C]
      refine ⟨u+q,?_⟩
      change h*P.derivative-R=P*q at hq
      linear_combination P*hu+(X-C a)*hq
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ i =>
        have le : s.length ≤ i := by simpa using hi
        have p0 : P.coeff (i+1)=0 := coeff_eq_zero_of_natDegree_lt (by dsimp [P];omega)
        simp only [coeff_add,coeff_C_mul,p0,mul_zero,coeff_X_sub_C_mul,small i le,small (i+1) (by omega),sub_zero,add_zero]
    · simp only [List.length_cons,Nat.add_sub_cancel,List.map_cons,List.sum_cons,coeff_add,coeff_C_mul]
      have ptop : P.coeff s.length=1 := by rw [←data.2];exact data.1
      rw [ptop,mul_one]
      cases ss : s.length with
      | zero =>
        have sn : s=[] := List.length_eq_zero_iff.mp ss
        subst s
        simp [sub_mul,small]
      | succ k =>
        simp only [coeff_X_sub_C_mul,small (k+1) (by omega),mul_zero,sub_zero]
        simpa [ss] using congrArg (h.eval a+·) top

/-- Read the sum of h at the roots of G, with multiplicity, from its derivative. -/
theorem root_sum_of_remainder {G h A : ℂ[X]} (pos : 0<G.natDegree)
    (div : G∣h*G.derivative-A) (small : A.natDegree<G.natDegree) :
    A.coeff (G.natDegree-1)=G.leadingCoeff*(G.roots.map h.eval).sum := by
  let s := G.roots.toList
  have hs : (s:Multiset ℂ)=G.roots := Multiset.coe_toList _
  have len : s.length=G.natDegree := by simpa [s] using (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  have eqG : G=C G.leadingCoeff*rootProd s := by
    calc
      G = C G.leadingCoeff*(G.roots.map fun x => X-C x).prod := (IsAlgClosed.splits G).eq_prod_roots
      _ = _ := by rw [←hs];rfl
  obtain ⟨R,⟨q,hq⟩,bound,top⟩ := residue_witness s h
  have dv : G∣h*G.derivative-C G.leadingCoeff*R := by
    refine ⟨q,?_⟩
    conv_lhs => arg 1;arg 2;rw [eqG,derivative_C_mul]
    nth_rw 3 [eqG]
    linear_combination C G.leadingCoeff*hq
  have eq : A=C G.leadingCoeff*R := by
    have dd : G∣A-C G.leadingCoeff*R := by
      convert dvd_sub dv div using 1 <;> ring
    by_contra n
    have hh := natDegree_le_of_dvd dd (sub_ne_zero.mpr n)
    have nr : R.natDegree ≤ G.natDegree-1 := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => bound i (by omega)
    have ub := natDegree_sub_le A (C G.leadingCoeff*R)
    have ur := natDegree_C_mul_le G.leadingCoeff R
    omega
  rw [eq,coeff_C_mul,←len,top]
  congr 1
  rw [←hs]
  rfl

abbrev toComplex := algebraMap ℚ ℂ
def fiber (g : ℚ[X]) (z : ℂ) := (g.map toComplex-C z).roots
def fiberSum (g h : ℚ[X]) (z : ℂ) := ((fiber g z).map fun t => aeval t h).sum

theorem fiber_card (g : ℚ[X]) (z : ℂ) : (fiber g z).card=g.natDegree := by
  rw [fiber,←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_sub_C,natDegree_map]

theorem of_fiber {g : ℚ[X]} {z t : ℂ} (ht : t∈fiber g z) : aeval t g=z := by
  have h := (mem_roots'.mp ht).2
  simpa [IsRoot,eval_map,aeval_def,toComplex] using sub_eq_zero.mp (show (g.map toComplex).eval t-z=0 by simpa [IsRoot] using h)

private theorem quotient_degree {g h : ℚ[X]} (hg : g≠0) (hq : h/g≠0) :
    g.natDegree+(h/g).natDegree=h.natDegree := by
  have h0 : h≠0 := fun e => by simp [e] at hq
  have eq := degree_add_div hg (le_of_not_gt (fun lt => hq ((Polynomial.div_eq_zero_iff hg).mpr lt)))
  rw [degree_eq_natDegree hg,degree_eq_natDegree hq,degree_eq_natDegree h0,←Nat.cast_add] at eq
  exact_mod_cast eq

private theorem small_trace {g h : ℚ[X]} (pos : 0<g.natDegree) (low : h.natDegree<g.natDegree) :
    ∃ a : ℚ, ∀ z : ℂ, fiberSum g h z=(a:ℂ) := by
  let u := h*g.derivative
  let A := u/g
  let B := u%g
  let d := g.natDegree
  have g0 : g≠0 := by intro e;simp [e] at pos
  have bdeg : B.natDegree<d := natDegree_mod_lt _ pos.ne'
  have da (ha : A≠0) : A.natDegree+1<d := by
    have qd := quotient_degree g0 ha
    have ub := natDegree_mul_le (p:=h) (q:=g.derivative)
    have gb := natDegree_derivative_le g
    change g.natDegree+A.natDegree=u.natDegree at qd
    change u.natDegree ≤ _ at ub
    dsimp only [d];omega
  have ea : A.coeff (d-1)=0 := by
    by_cases ha : A=0
    · simp [ha]
    exact coeff_eq_zero_of_natDegree_lt (by have := da ha;omega)
  refine ⟨B.coeff (d-1)/g.leadingCoeff,?_⟩
  intro z
  let G := g.map toComplex-C z
  have gd : G.natDegree=d := by simp [G,d,natDegree_sub_C,natDegree_map]
  have gl : G.leadingCoeff=toComplex g.leadingCoeff := by
    dsimp [G];rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_map]
    exact (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by simpa [natDegree_map] using pos)))
  let H := B.map toComplex+C z*(A.map toComplex)
  have hgH : G∣h.map toComplex*G.derivative-H := by
    refine ⟨A.map toComplex,?_⟩
    have eq := congrArg (Polynomial.map toComplex) (EuclideanDomain.mod_add_div u g)
    simp only [Polynomial.map_add,Polynomial.map_mul] at eq
    change B.map toComplex+g.map toComplex*A.map toComplex=u.map toComplex at eq
    dsimp only [u] at eq
    rw [Polynomial.map_mul,←derivative_map] at eq
    dsimp only [G,H]
    rw [derivative_sub,derivative_C,sub_zero]
    linear_combination -eq
  have gh : H.natDegree<G.natDegree := by
    have add := natDegree_add_le (B.map toComplex) (C z*A.map toComplex)
    have mul := natDegree_C_mul_le z (A.map toComplex)
    rw [natDegree_map] at add mul
    have ad : A.natDegree<d := by by_cases ha : A=0;simpa [ha,d] using pos;have := da ha;omega
    change H.natDegree ≤ _ at add
    omega
  have eq := root_sum_of_remainder (gd ▸ pos) hgH gh
  rw [gd,gl] at eq
  simp only [eval_map,←aeval_def] at eq
  change H.coeff (d-1)=toComplex g.leadingCoeff*fiberSum g h z at eq
  simp only [H,coeff_add,coeff_C_mul,coeff_map,ea,map_zero,mul_zero,add_zero] at eq
  have unit : (g.leadingCoeff:ℂ)≠0 := by exact_mod_cast leadingCoeff_ne_zero.mpr g0
  push_cast
  apply (eq_div_iff unit).mpr
  exact (mul_comm _ _).trans eq.symm

theorem trace_exists {g h : ℚ[X]} {k : ℕ} (pos : 0<g.natDegree)
    (small : h.natDegree<(k+1)*g.natDegree) :
    ∃ P : ℚ[X], P.natDegree≤k ∧ ∀ z : ℂ, fiberSum g h z=aeval z P := by
  induction k generalizing h with
  | zero =>
    obtain ⟨a,ha⟩ := small_trace pos (by simpa using small)
    exact ⟨C a,by simp,by intro z;simpa using ha z⟩
  | succ k ih =>
    have g0 : g≠0 := by intro e;simp [e] at pos
    have qdeg : (h/g).natDegree<(k+1)*g.natDegree := by
      by_cases eq : h/g=0
      · rw [eq,natDegree_zero];positivity
      have qd := quotient_degree g0 eq
      rw [add_mul,one_mul] at small
      omega
    obtain ⟨P,dp,tP⟩ := ih qdeg
    obtain ⟨a,ta⟩ := small_trace (h:=h%g) pos (natDegree_mod_lt _ pos.ne')
    refine ⟨C a+X*P,?_,?_⟩
    · have pl := natDegree_mul_le (p:=(X:ℚ[X])) (q:=P)
      rw [natDegree_C_add];simp only [natDegree_X] at pl;omega
    intro z
    have vals (t : ℂ) (ht : t∈fiber g z) : aeval t h=aeval t (h%g)+z*aeval t (h/g) := by
      have eq := congrArg (aeval t) (EuclideanDomain.mod_add_div h g)
      simpa [of_fiber ht] using eq.symm
    have eq := congrArg Multiset.sum (Multiset.map_congr rfl vals)
    simp only [Multiset.sum_map_add,Multiset.sum_map_mul_left] at eq
    change fiberSum g h z=fiberSum g (h%g) z+z*fiberSum g (h/g) z at eq
    simpa [ta,tP] using eq

theorem fiberSum_congr {g h k : ℚ[X]} {z : ℂ} (eq : ∀ t∈fiber g z,aeval t h=aeval t k) :
    fiberSum g h z=fiberSum g k z := congrArg Multiset.sum (Multiset.map_congr rfl eq)

theorem fiberSum_const_on {g h : ℚ[X]} {z v : ℂ} (eq : ∀ t∈fiber g z,aeval t h=v) :
    fiberSum g h z=g.natDegree*v := by
  have con := congrArg Multiset.sum (Multiset.map_congr (s:=fiber g z) (g:=fun _ => v) rfl eq)
  simpa [fiberSum,Multiset.map_const',fiber_card,nsmul_eq_mul] using con

/-- A leading term proportional to g^k gives the same leading term,
multiplied by the number of sheets, in the trace polynomial. -/
theorem trace_with_lead {g h : ℚ[X]} {k : ℕ} {a : ℚ} (pos : 0<g.natDegree) (hk : 0<k)
    (sm : (h-C a*g^k).natDegree<k*g.natDegree) :
    ∃ P : ℚ[X], P.natDegree≤k ∧ P.coeff k=g.natDegree*a ∧
      ∀ z : ℂ, fiberSum g h z=aeval z P := by
  let r := h-C a*g^k
  have sk : k-1+1=k := by omega
  obtain ⟨Q,qd,qeval⟩ := trace_exists (h:=r) (k:=k-1) pos (by simpa only [sk] using sm)
  refine ⟨Q+C ((g.natDegree:ℚ)*a)*X^k,?_,?_,?_⟩
  · apply (natDegree_add_le ..).trans (max_le (by omega) _)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
  · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (show Q.natDegree<k by omega),zero_add,coeff_C_mul]
    simp
  intro z
  have point (t : ℂ) (mem : t∈fiber g z) : aeval t h=aeval t r+(a:ℂ)*z^k := by
    dsimp only [r]
    simp [of_fiber mem]
  have eq := congrArg Multiset.sum (Multiset.map_congr rfl point)
  rw [Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,fiber_card,nsmul_eq_mul] at eq
  change fiberSum g h z=fiberSum g r z+_ at eq
  rw [qeval z] at eq
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X]
  push_cast
  rw [eq]
  congr 1
  push_cast
  simp [mul_assoc,Algebra.algebraMap_eq_smul_one]

/-- The top coefficients of the first and second traces come from the
same scalar, even when the polynomial has degree strictly below 3 deg g. -/
theorem first_two_traces {g h : ℚ[X]} (pos : 0<g.natDegree) (small : h.natDegree≤3*g.natDegree) :
    ∃ a : ℚ, ∃ P Q : ℚ[X], (h-C a*g^3).natDegree<3*g.natDegree ∧
      P.natDegree≤3 ∧ P.coeff 3=g.natDegree*a ∧ (∀ z : ℂ,fiberSum g h z=aeval z P) ∧
      Q.natDegree≤6 ∧ Q.coeff 6=g.natDegree*a^2 ∧ (∀ z : ℂ,fiberSum g (h^2) z=aeval z Q) := by
  let d := g.natDegree
  let a := h.coeff (3*d)/g.leadingCoeff^3
  have g0 : g≠0 := by intro e;simp [e] at pos
  have lc : g.leadingCoeff^3≠0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr g0)
  have gd : (g^3).natDegree=3*d := by rw [natDegree_pow]
  have glead : (g^3).coeff (3*d)=g.leadingCoeff^3 := by rw [←gd,coeff_natDegree,leadingCoeff_pow]
  let r := h-C a*g^3
  have cr : r.coeff (3*d)=0 := by simp [r,coeff_sub,coeff_C_mul,glead,a,lc]
  have cd := natDegree_C_mul_le a (g^3)
  have dr : r.natDegree<3*d := by
    have sub := natDegree_sub_le h (C a*g^3)
    change r.natDegree ≤ _ at sub
    change h.natDegree ≤ 3*d at small
    by_contra! bad
    have e : r.natDegree=3*d := by omega
    rw [←e,coeff_natDegree,leadingCoeff_eq_zero] at cr
    rw [cr,natDegree_zero] at e
    dsimp [d] at e;omega
  have next : (h^2-C (a^2)*g^6).natDegree<6*d := by
    rw [show h^2-C (a^2)*g^6=r*(h+C a*g^3) by dsimp [r];rw [map_pow];ring]
    have hb := natDegree_add_le h (C a*g^3)
    have prod := natDegree_mul_le (p:=r) (q:=h+C a*g^3)
    change h.natDegree ≤ 3*d at small
    omega
  obtain ⟨P,dp,cp,tp⟩ := trace_with_lead pos (by decide) dr
  obtain ⟨Q,dq,cq,tq⟩ := trace_with_lead pos (by decide) next
  exact ⟨a,P,Q,dr,dp,cp,tp,dq,cq,tq⟩

end
end A066023.Parametric
