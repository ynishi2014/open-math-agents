import A066023FiberTrace
namespace A066023.Parametric
open Polynomial
noncomputable section

theorem primitive_seven {z : ℂ} (hz : z^7=1) (ne : z≠1) : IsPrimitiveRoot z 7 :=
  isPrimitiveRoot_of_mem_nthRootsFinset (by decide) ((mem_nthRootsFinset (by decide) _).mpr hz) ne

/-- Values at one rational point and a primitive seventh root determine a
rational polynomial of degree at most six. -/
theorem primitive_interpolate {P Q : ℚ[X]} {z : ℂ} (pr : IsPrimitiveRoot z 7)
    (degP : P.natDegree≤6) (degQ : Q.natDegree≤6)
    (one : P.eval 1=Q.eval 1) (atZ : aeval z P=aeval z Q) : P=Q := by
  apply sub_eq_zero.mp
  have dv : X-C (1:ℚ)∣P-Q := dvd_iff_isRoot.mpr (by simp [IsRoot,one])
  obtain ⟨R,eq⟩ := dv
  by_cases rz : R=0
  · simpa [rz] using eq
  have ns := natDegree_sub_le P Q
  rw [eq,natDegree_mul (X_sub_C_ne_zero _) rz,natDegree_X_sub_C] at ns
  have eval := congrArg (aeval z) eq
  simp only [map_sub,map_mul,aeval_X,aeval_C,map_one,atZ,sub_self] at eval
  have zne : z≠1 := pr.ne_one (by decide)
  have root : aeval z R=0 := (mul_eq_zero.mp eval.symm).resolve_left (sub_ne_zero.mpr zne)
  have dvd := minpoly.dvd ℚ z root
  rw [←cyclotomic_eq_minpoly_rat pr (by decide)] at dvd
  have bound := natDegree_le_of_dvd dvd rz
  rw [natDegree_cyclotomic] at bound
  rw [show (7:ℕ).totient=6 by decide] at bound
  omega

def moments (k : ℕ) : List ℕ → ℚ[X]
  | [] => 0
  | j::js => X^(k*j)+moments k js

theorem moment_degree {s : List ℕ} {k D : ℕ} (h : ∀ j∈s,k*j≤D) :
    (moments k s).natDegree≤D := by
  induction s with
  | nil => simp [moments]
  | cons j s ih =>
    apply (natDegree_add_le _ _).trans
    exact max_le (by rw [natDegree_X_pow];exact h _ (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem moment_eval (k : ℕ) (s : List ℕ) (z : ℂ) :
    aeval z (moments k s)=(s.map fun i => z^(k*i)).sum := by
  induction s with
  | nil => simp [moments]
  | cons i s ih => simp [moments,ih]

theorem moment_one (k : ℕ) (s : List ℕ) : (moments k s).eval 1=s.length := by
  induction s with
  | nil => simp [moments]
  | cons j s ih => simp [moments,ih,add_comm]

theorem moment_coeff {k : ℕ} (pos : 0<k) (s : List ℕ) (j : ℕ) :
    (moments k s).coeff (k*j)=s.count j := by
  induction s with
  | nil => simp [moments]
  | cons i s ih =>
    by_cases eq : i=j
    · subst i;simp [moments,ih,List.count_cons,add_comm]
    · have ne : k*i≠k*j := fun he => eq (Nat.eq_of_mul_eq_mul_left pos he)
      simp [moments,ih,coeff_X_pow,ne,Ne.symm ne,List.count_cons,eq,Ne.symm eq]

/-- Collect the sheet labels above a primitive seventh root, recording both moments. -/
theorem full_fiber_labels_at {g h : ℚ[X]} {w z : ℂ} (hw : w^7=1) (pr : IsPrimitiveRoot z 7) (hd : g^7-1∣h^7-1) :
    ∃ s : List ℕ, s.length=g.natDegree ∧ (∀ j∈s,j<7) ∧
      (∀ t∈fiber g w,∃ j∈s,aeval t h=z^j) ∧
      (∀ j∈s,∃ t∈fiber g w,aeval t h=z^j) ∧
      fiberSum g h w=aeval z (moments 1 s) ∧ fiberSum g (h^2) w=aeval z (moments 2 s) := by
  classical
  have get (t : ℂ) (ht : t∈fiber g w) : ∃ j : ℕ, j<7 ∧ z^j=aeval t h := by
    obtain ⟨K,eq⟩ := hd
    have he := congrArg (aeval t) eq
    simp only [map_sub,map_pow,map_one,map_mul,of_fiber ht,hw,sub_self,zero_mul] at he
    exact pr.eq_pow_of_pow_eq_one (sub_eq_zero.mp he)
  let L := (fiber g w).toList
  let f (t : ℂ) := if p : t∈fiber g w then (get t p).choose else 0
  have spec (t : ℂ) (ht : t∈L) : f t<7 ∧ z^(f t)=aeval t h := by
    have hv : t∈fiber g w := by simpa [L] using ht
    simpa [f,hv] using (get t hv).choose_spec
  refine ⟨L.map f,by simp [L,fiber_card],?_,?_,?_,?_,?_⟩
  · intro i mem;obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem;exact (spec t ht).1
  · intro t ht
    have mem : t∈L := by simpa [L] using ht
    exact ⟨f t,List.mem_map_of_mem mem,(spec t mem).2.symm⟩
  · intro j hj
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
    exact ⟨t,by simpa [L] using ht,(spec t ht).2.symm⟩
  · rw [moment_eval]
    change ((fiber g w).map fun t => aeval t h).sum=_
    conv_lhs => rw [←Multiset.coe_toList (fiber g w)]
    change (L.map fun t => aeval t h).sum=_
    rw [List.map_map];congr 1
    apply List.map_congr_left
    intro t ht;simp [(spec t ht).2]
  · rw [moment_eval]
    change ((fiber g w).map fun t => aeval t (h^2)).sum=_
    conv_lhs => rw [←Multiset.coe_toList (fiber g w)]
    change (L.map fun t => aeval t (h^2)).sum=_
    rw [List.map_map];congr 1
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply,map_pow,←(spec t ht).2,←pow_mul,Nat.mul_comm]

theorem fiber_labels_at {g h : ℚ[X]} {w z : ℂ} (hw : w^7=1) (pr : IsPrimitiveRoot z 7) (hd : g^7-1∣h^7-1) :
    ∃ s : List ℕ, s.length=g.natDegree ∧ (∀ j∈s,j<7) ∧
      (∀ t∈fiber g w,∃ j∈s,aeval t h=z^j) ∧
      fiberSum g h w=aeval z (moments 1 s) ∧ fiberSum g (h^2) w=aeval z (moments 2 s) := by
  obtain ⟨s,len,low,forward,_,first,second⟩ := full_fiber_labels_at hw pr hd
  exact ⟨s,len,low,forward,first,second⟩

theorem fiber_labels {g h : ℚ[X]} {z : ℂ} (pr : IsPrimitiveRoot z 7) (hd : g^7-1∣h^7-1) :
    ∃ s : List ℕ, s.length=g.natDegree ∧ (∀ j∈s,j<7) ∧
      (∀ t∈fiber g z,∃ j∈s,aeval t h=z^j) ∧
      fiberSum g h z=aeval z (moments 1 s) ∧ fiberSum g (h^2) z=aeval z (moments 2 s) :=
  fiber_labels_at pr.pow_eq_one pr hd

theorem eval_at_one (P : ℚ[X]) : aeval (1:ℂ) P=((P.eval (1:ℚ):ℚ):ℂ) := by
  calc
    _ = toComplex (P.eval 1) := by simpa only [aeval_def,map_one] using eval₂_at_apply (p:=P) toComplex 1
    _ = _ := by simpa using map_ratCast toComplex (P.eval 1)

/-- The first two moments force a single cubic branch, or exclusively the
three lower branches, simultaneously above every primitive seventh root. -/
theorem label_alternative {g h : ℚ[X]} (pos : 0<g.natDegree) (small : h.natDegree≤3*g.natDegree)
    (hd : g^7-1∣h^7-1) (lin : g-1∣h-1) :
    ∃ a : ℚ, (h-C a*g^3).natDegree<3*g.natDegree ∧
      ∀ z : ℂ, IsPrimitiveRoot z 7 →
        (a=1 ∧ ∀ t∈fiber g z, aeval t h=z^3) ∨
        (a=0 ∧ ∀ t∈fiber g z, ∃ j : ℕ,j≤2 ∧ aeval t h=z^j) := by
  obtain ⟨a,P,Q,rest,dp,cp,tp,dq,cq,tq⟩ := first_two_traces pos small
  refine ⟨a,rest,?_⟩
  have h1 (t : ℂ) (ht : t∈fiber g 1) : aeval t h=1 := by
    obtain ⟨K,eq⟩ := lin
    have e := congrArg (aeval t) eq
    simp only [map_sub,map_one,map_mul,of_fiber ht,sub_self,zero_mul] at e
    exact sub_eq_zero.mp e
  have p1 : P.eval 1=g.natDegree := by
    have e := (tp 1).symm.trans (fiberSum_const_on h1)
    rw [eval_at_one,mul_one] at e
    exact_mod_cast e
  have q1 : Q.eval 1=g.natDegree := by
    have q (t : ℂ) (ht : t∈fiber g 1) : aeval t (h^2)=1 := by simp [h1 t ht]
    have e := (tq 1).symm.trans (fiberSum_const_on q)
    rw [eval_at_one,mul_one] at e
    exact_mod_cast e
  intro z pr
  obtain ⟨s,len,all,labels,first,second⟩ := fiber_labels pr hd
  have pe := primitive_interpolate pr (dp.trans (by decide : 3≤6))
    (moment_degree (k:=1) (D:=6) (fun i hi => by have := all i hi;omega))
    (by rw [moment_one,len,p1]) ((tp z).symm.trans first)
  have low (i : ℕ) (hi : i∈s) : i≤3 := by
    by_contra! large
    have e := congrArg (fun p : ℚ[X] => p.coeff (1*i)) pe
    rw [moment_coeff (by decide),one_mul,coeff_eq_zero_of_natDegree_lt (dp.trans_lt large)] at e
    have := List.count_pos_iff.mpr hi
    norm_cast at e
    omega
  have qe := primitive_interpolate pr dq (moment_degree (k:=2) (D:=6) (fun i hi => by have := low i hi;omega))
    (by rw [moment_one,len,q1]) ((tq z).symm.trans second)
  have eq1 := congrArg (fun p : ℚ[X] => p.coeff (1*3)) pe
  have eq2 := congrArg (fun p : ℚ[X] => p.coeff (2*3)) qe
  rw [moment_coeff (by decide),show 1*3=3 by decide,cp] at eq1
  rw [moment_coeff (by decide),show 2*3=6 by decide,cq] at eq2
  have dpos : (g.natDegree:ℚ)≠0 := by exact_mod_cast pos.ne'
  have aa : a^2=a := mul_left_cancel₀ dpos (eq2.trans eq1.symm)
  rcases mul_eq_zero.mp (show a*(a-1)=0 by nlinarith only [aa]) with zero|one
  · right;refine ⟨zero,?_⟩;intro t ht
    obtain ⟨i,hi,eq⟩ := labels t ht
    have count : s.count 3=0 := by rw [zero,mul_zero] at eq1;exact_mod_cast eq1.symm
    have le := low i hi
    have ne : i≠3 := fun e => (List.not_mem_of_count_eq_zero count) (e ▸ hi)
    exact ⟨i,by omega,eq⟩
  · left
    have a1 : a=1 := sub_eq_zero.mp one
    refine ⟨a1,?_⟩;intro t ht
    obtain ⟨i,hi,eq⟩ := labels t ht
    have count : s.count 3=s.length := by rw [a1,mul_one] at eq1;rw [len];exact_mod_cast eq1.symm
    rwa [←List.count_eq_length.mp count i hi] at eq

end
end A066023.Parametric
