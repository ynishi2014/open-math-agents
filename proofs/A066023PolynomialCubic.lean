import A066023PolynomialLift
namespace A066023.Parametric
open Polynomial
noncomputable section

private abbrev Ψ := sevenSum (X:ℚ[X])

private theorem psi_degree : Ψ.natDegree=6 := by unfold Ψ sevenSum;compute_degree!
private theorem psi_one : Ψ.eval 1=7 := by norm_num [Ψ,sevenSum]
private theorem psi_vanish {z : ℂ} (pr : IsPrimitiveRoot z 7) : aeval z Ψ=0 := by
  have eq := geometric z
  rw [pr.pow_eq_one,sub_self,mul_eq_zero] at eq
  simpa [Ψ,sevenSum] using eq.resolve_left (sub_ne_zero.mpr (pr.ne_one (by decide)))
private theorem psi_three : Ψ.coeff 3=1 := by norm_num [Ψ,sevenSum,coeff_X_pow,coeff_X,coeff_one]
private theorem psi_six : Ψ.coeff 6=1 := by norm_num [Ψ,sevenSum,coeff_X_pow,coeff_X,coeff_one]

private theorem bounded_add {P : ℚ[X]} {d : ℚ} (le : P.natDegree≤6) :
    (P+C d*Ψ).natDegree≤6 :=
  (natDegree_add_le ..).trans (max_le le ((natDegree_C_mul_le ..).trans psi_degree.le))

/-- At the rational fiber the first two traces agree, and their common value
is at most the size of the fiber. This also permits nontrivial seventh roots. -/
private theorem rational_fiber_moments {g h P Q : ℚ[X]} (dv : g^7-1∣h^7-1)
    (tp : fiberSum g h 1=aeval (1:ℂ) P) (tq : fiberSum g (h^2) 1=aeval (1:ℂ) Q) :
    Q.eval 1=P.eval 1 ∧ P.eval 1≤g.natDegree := by
  let z := Complex.exp (2*Real.pi*Complex.I/7)
  have pr : IsPrimitiveRoot z 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  obtain ⟨s,len,all,_,first,second⟩ := fiber_labels_at (w:=1) (by norm_num) pr dv
  let δ : ℚ := (g.natDegree-P.eval 1)/7
  have id : C (P.eval 1)+C δ*Ψ=moments 1 s := by
    apply primitive_interpolate pr (bounded_add (by simp)) (moment_degree (fun i hi => by have := all i hi;omega))
    · simp only [eval_add,eval_C,eval_mul,psi_one,moment_one,len,δ];ring
    · simp only [map_add,map_mul,aeval_C,psi_vanish pr,mul_zero,add_zero]
      rw [←first,tp,eval_at_one]
      rfl
  have cs := congrArg (fun v : ℚ[X] => v.coeff 6) id
  rw [coeff_add,coeff_C_mul,psi_six,mul_one,coeff_C_of_ne_zero (by decide),zero_add] at cs
  have cd : δ=(s.count 6:ℚ) := cs.trans (by simpa using moment_coeff (by decide : 0<1) s 6)
  have pr2 : IsPrimitiveRoot (z^2) 7 := by exact pr.pow_of_coprime 2 (by decide)
  have sq : aeval z (moments 2 s)=aeval (z^2) (moments 1 s) := by
    rw [moment_eval,moment_eval]
    simp only [one_mul,pow_mul]
  have eq := congrArg (aeval (z^2)) id
  simp only [map_add,map_mul,aeval_C,psi_vanish pr2,mul_zero,add_zero] at eq
  constructor
  · have at1 := tq.symm.trans (second.trans (sq.trans eq.symm))
    rw [eval_at_one] at at1
    change ((Q.eval 1:ℚ):ℂ)=((P.eval 1:ℚ):ℂ) at at1
    exact_mod_cast at1
  · have nonneg : 0≤δ := cd ▸ Nat.cast_nonneg _
    dsimp [δ] at nonneg;linarith

private def doubled (s : List ℕ) := s.map fun i => (2*i)%7

private theorem double_eval (s : List ℕ) {z : ℂ} (hz : z^7=1) :
    aeval z (moments 1 (doubled s))=aeval z (moments 2 s) := by
  rw [moment_eval,moment_eval];simp only [doubled,List.map_map,Function.comp_apply,one_mul]
  congr 1;apply List.map_congr_left;intro i _
  change z^((2*i)%7)=z^(2*i)
  nth_rw 2 [←Nat.mod_add_div (2*i) 7]
  rw [pow_add,pow_mul,hz,one_pow,mul_one]

private theorem double_count (s : List ℕ) (low : ∀ i∈s,i<7) : (doubled s).count 6=s.count 3 := by
  induction s with
  | nil => rfl
  | cons j js ih =>
    have bound := low j (by simp)
    have eq : (2*j)%7=6 ↔ j=3 := by omega
    have tailCount : (doubled js).count 6=js.count 3 := ih (fun i hi => low i (by simp [hi]))
    change (((2*j)%7)::doubled js).count 6=_
    simp only [List.count_cons,tailCount,beq_iff_eq,decide_eq_true_eq] 
    by_cases e : j=3
    · subst j;simp
    · simp [e,eq.not.mpr e,Ne.symm e,Ne.symm (eq.not.mpr e)]

/-- At full cubic degree a rational polynomial has to be the cubic branch,
including when the rational fiber selects nontrivial roots of unity. -/
theorem unity_of_cubic_degree {g h : ℚ[X]} (pos : 0<g.natDegree)
    (degree : h.natDegree=3*g.natDegree) (dv : g^7-1∣h^7-1) : h=g^3 := by
  obtain ⟨a,P,Q,rest,dp,cp,tp,dq,cq,tq⟩ := first_two_traces pos degree.le
  obtain ⟨q1,le⟩ := rational_fiber_moments dv (tp 1) (tq 1)
  let δ : ℚ := (g.natDegree-P.eval 1)/7
  have δp : 0≤δ := div_nonneg (sub_nonneg.mpr le) (by decide)
  have a0 : a≠0 := by intro zero;rw [zero,map_zero,zero_mul,sub_zero,degree] at rest;omega
  have all_three (z : ℂ) (pr : IsPrimitiveRoot z 7) (t : ℂ) (ht : t∈fiber g z) : aeval t h=z^3 := by
    obtain ⟨s,len,all,labels,first,second⟩ := fiber_labels pr dv
    have pEq : P+C δ*Ψ=moments 1 s := by
      apply primitive_interpolate pr (bounded_add (dp.trans (by decide))) (moment_degree (fun i hi => by have := all i hi;omega))
      · simp only [eval_add,eval_mul,eval_C,psi_one,moment_one,len,δ];ring
      · simp only [map_add,map_mul,psi_vanish pr,mul_zero,add_zero];exact (tp _).symm.trans first
    have qEq : Q+C δ*Ψ=moments 1 (doubled s) := by
      apply primitive_interpolate pr (bounded_add dq) (moment_degree (fun i hi => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;omega))
      · simp only [eval_add,eval_mul,eval_C,psi_one,moment_one,doubled,List.length_map,len,q1,δ];ring
      · simp only [map_add,map_mul,psi_vanish pr,mul_zero,add_zero]
        exact (tq _).symm.trans (second.trans (double_eval s pr.pow_eq_one).symm)
    have firstC := congrArg (fun v : ℚ[X] => v.coeff 3) pEq
    have secondC := congrArg (fun v : ℚ[X] => v.coeff 6) qEq
    have c3 : (moments 1 s).coeff 3=s.count 3 := by simpa using moment_coeff (by decide : 0<1) s 3
    have c6 : (moments 1 (doubled s)).coeff 6=s.count 3 := by
      simpa only [one_mul,double_count s all] using moment_coeff (by decide : 0<1) (doubled s) 6
    rw [coeff_add,coeff_C_mul,psi_three,mul_one,cp,c3] at firstC
    rw [coeff_add,coeff_C_mul,psi_six,mul_one,cq,c6] at secondC
    have dpos : (g.natDegree:ℚ)≠0 := by exact_mod_cast pos.ne'
    have idem : a^2=a := mul_left_cancel₀ dpos (by linarith only [firstC,secondC])
    have one : a=1 := sub_eq_zero.mp ((mul_eq_zero.mp (show a*(a-1)=0 by nlinarith only [idem])).resolve_left a0)
    rw [one,mul_one,←len] at firstC
    have full : s.count 3=s.length := by
      have b : (s.length:ℚ) ≤ (s.count 3:ℚ) := by linarith only [firstC,δp]
      exact le_antisymm (List.count_le_length ..) (by exact_mod_cast b)
    obtain ⟨j,hj,e⟩ := labels t ht
    rwa [←List.count_eq_length.mp full j hj] at e
  have pk (j : ℕ) (jh : j<7) (ne : j≠3) : IsCoprime (sevenSum g) (h-g^j) := by
    apply power_coprime pos;intro z pr t ht eq
    exact ne (pr.pow_inj jh (by decide : 3<7) (eq.symm.trans (all_three z pr t ht)))
  have c0 := (pk 0 (by decide) (by decide)).mul_right (pk 1 (by decide) (by decide))
  have c1 := (c0.mul_right (pk 2 (by decide) (by decide))).mul_right (pk 4 (by decide) (by decide))
  have c2 := (c1.mul_right (pk 5 (by decide) (by decide))).mul_right (pk 6 (by decide) (by decide))
  have d : sevenSum g∣h-g^3 := c2.dvd_of_dvd_mul_right (by convert product_dvd dv using 1 <;> ring)
  by_contra ne
  have lower := natDegree_le_of_dvd d (sub_ne_zero.mpr ne)
  rw [sum_degree] at lower
  have upper := natDegree_sub_le h (g^3);rw [degree,natDegree_pow] at upper
  omega

theorem polynomial_of_cubic_degree {g f : ℚ[X]} (pos : 0<g.natDegree)
    (degree : f.natDegree=3*g.natDegree) (dv : g^7+1∣f^7+1) : f=g^3 := by
  have d : (-g)^7-1∣(-f)^7-1 := by obtain ⟨q,e⟩ := dv;exact ⟨q,by linear_combination -e⟩
  have e := unity_of_cubic_degree (by simpa using pos) (by simpa using degree) d
  linear_combination -e
end
end A066023.Parametric
