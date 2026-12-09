import Mathlib

/-! # Exact identities from evaluations in a large integer base

A signed list with total coefficient mass below the base has zero encoding
only if every coefficient sum is zero. Exponents encode the two variables
by Kronecker substitution. Expansion is used in the soundness proof only.
-/

namespace A066023.Kronecker

abbrev Digits := List (ℕ × ℤ)

private def linear {R : Type*} [CommRing R] (d : Digits) (f : ℕ → R) : R :=
  (d.map (fun p => (p.2:R)*f p.1)).sum

private def mass (d : Digits) : ℤ := (d.map (fun p => |p.2|)).sum

private def zeroCoeff : Digits → ℤ
  | [] => 0
  | (0,c)::l => c+zeroCoeff l
  | (_+1,_)::l => zeroCoeff l

private def tail : Digits → Digits
  | [] => []
  | (0,_)::l => tail l
  | (i+1,c)::l => (i,c)::tail l

private lemma split {R : Type*} [CommRing R] (d : Digits) (f : ℕ → R) :
    linear d f=(zeroCoeff d:R)*f 0+linear (tail d) (fun k => f (k+1)) := by
  induction d with
  | nil => simp [linear,zeroCoeff,tail]
  | cons p l ih =>
    obtain ⟨i,c⟩ := p
    cases i <;> simp [linear,zeroCoeff,tail,add_mul] at ih ⊢ <;> linear_combination ih

private lemma code_split (d : Digits) (B : ℤ) :
    linear d (B^·)=zeroCoeff d+B*linear (tail d) (B^·) := by
  rw [split]
  simp only [Int.cast_id, pow_zero, mul_one]
  congr 1
  unfold linear
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [pow_succ]
  ring

private lemma finite_mass (d : Digits) : |zeroCoeff d| ≤ mass d ∧ mass (tail d) ≤ mass d := by
  induction d with
  | nil => simp [zeroCoeff,mass,tail]
  | cons p l ih =>
    obtain ⟨i,c⟩ := p
    cases i <;> simp [zeroCoeff,mass,tail] at ih ⊢
    · constructor
      · exact (abs_add_le _ _).trans (by linarith only [ih.1])
      · linarith only [ih.2,abs_nonneg c]
    · constructor <;> linarith only [ih.1,ih.2,abs_nonneg c]

private lemma tail_degree {h : ℕ} (d : Digits) (hd : ∀ p∈d, p.1<h+1) :
    ∀ p∈tail d, p.1<h := by
  induction d with
  | nil => simp [tail]
  | cons p l ih =>
    obtain ⟨i,c⟩ := p
    have hl := ih (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    cases i with
    | zero => exact hl
    | succ i =>
      intro z hz
      rcases List.mem_cons.mp hz with he|hh
      · subst z;exact Nat.lt_of_succ_lt_succ (hd _ (List.mem_cons_self ..))
      · exact hl z hh

private theorem code_zero {R : Type*} [CommRing R] (h : ℕ) (d : Digits) (B : ℤ)
    (hdeg : ∀ p∈d, p.1<h) (hb : 0<B) (hm : mass d<B) (hz : linear d (B^·)=0) :
    ∀ f : ℕ → R, linear d f=0 := by
  induction h generalizing d with
  | zero =>
    cases d with
    | nil => simp [linear]
    | cons p l => exact False.elim (Nat.not_lt_zero _ (hdeg p (by simp)))
  | succ h ih =>
    rw [code_split] at hz
    have hc : zeroCoeff d=0 := by
      apply @Int.eq_zero_of_abs_lt_dvd B (zeroCoeff d)
      · exact ⟨-linear (tail d) (B^·),by linear_combination hz⟩
      · exact (finite_mass d).1.trans_lt hm
    rw [hc,zero_add] at hz
    have ht := (mul_eq_zero.mp hz).resolve_left hb.ne'
    intro f
    rw [split,hc,Int.cast_zero,zero_mul,zero_add]
    exact ih (tail d) (tail_degree d hdeg) ((finite_mass d).2.trans_lt hm) ht _

abbrev Terms := List (ℕ × ℕ × ℤ)

private def evalTerms {R : Type*} [CommRing R] (t : Terms) (x y : R) : R :=
  (t.map (fun z => (z.2.2:R)*x^z.1*y^z.2.1)).sum

private def termMass (t : Terms) : ℤ := (t.map (fun z => |z.2.2|)).sum

private def times (t s : Terms) : Terms :=
  t.flatMap fun a => s.map fun b => (a.1+b.1,a.2.1+b.2.1,a.2.2*b.2.2)

private lemma eval_append {R : Type*} [CommRing R] (t s : Terms) (x y : R) :
    evalTerms (t++s) x y=evalTerms t x y+evalTerms s x y := by simp [evalTerms]

private lemma mass_append (t s : Terms) : termMass (t++s)=termMass t+termMass s := by simp [termMass]

private lemma single_times {R : Type*} [CommRing R] (a : ℕ × ℕ × ℤ) (s : Terms) (x y : R) :
    evalTerms (s.map fun b => (a.1+b.1,a.2.1+b.2.1,a.2.2*b.2.2)) x y =
      ((a.2.2:R)*x^a.1*y^a.2.1)*evalTerms s x y := by
  induction s with
  | nil => simp [evalTerms]
  | cons b l ih => simp [evalTerms,pow_add] at ih ⊢; rw [ih];ring

private lemma single_mass (a : ℕ × ℕ × ℤ) (s : Terms) :
    termMass (s.map fun b => (a.1+b.1,a.2.1+b.2.1,a.2.2*b.2.2))=|a.2.2| * termMass s := by
  induction s with
  | nil => simp [termMass]
  | cons b l ih => simp [termMass,abs_mul] at ih ⊢; rw [ih];ring

private lemma eval_times {R : Type*} [CommRing R] (t s : Terms) (x y : R) :
    evalTerms (times t s) x y=evalTerms t x y*evalTerms s x y := by
  induction t with
  | nil => simp [times,evalTerms]
  | cons a l ih =>
    change evalTerms (_ ++ times l s) x y=_
    rw [eval_append,single_times,ih]
    simp [evalTerms]; ring

private lemma mass_times (t s : Terms) : termMass (times t s)=termMass t*termMass s := by
  induction t with
  | nil => simp [times,termMass]
  | cons a l ih =>
    change termMass (_ ++ times l s)=_
    rw [mass_append,single_mass,ih]
    simp [termMass]; ring

private def termPow (t : Terms) : ℕ → Terms
  | 0 => [(0,0,1)]
  | h+1 => times (termPow t h) t

private lemma eval_pow {R : Type*} [CommRing R] (t : Terms) (x y : R) (h : ℕ) :
    evalTerms (termPow t h) x y=(evalTerms t x y)^h := by
  induction h with
  | zero => simp [termPow,evalTerms]
  | succ h ih => rw [termPow,eval_times,ih,pow_succ]

private lemma mass_pow (t : Terms) (h : ℕ) : termMass (termPow t h)=(termMass t)^h := by
  induction h with
  | zero => simp [termPow,termMass]
  | succ h ih => rw [termPow,mass_times,ih,pow_succ]

inductive Expr where
  | c (a : ℤ) | x | y
  | add (a b : Expr) | mul (a b : Expr) | pow (a : Expr) (k : ℕ)
  deriving Inhabited

namespace Expr

def ev {R : Type*} [CommRing R] (x y : R) : Expr → R
  | .c a => a
  | .x => x
  | .y => y
  | .add a b => ev x y a+ev x y b
  | .mul a b => ev x y a*ev x y b
  | .pow a k => (ev x y a)^k

def bound : Expr → ℤ
  | .c a => |a|
  | .x | .y => 1
  | .add a b => bound a+bound b
  | .mul a b => bound a*bound b
  | .pow a k => (bound a)^k

def degreeX : Expr → ℕ
  | .c _ | .y => 0
  | .x => 1
  | .add a b => max a.degreeX b.degreeX
  | .mul a b => a.degreeX+b.degreeX
  | .pow a k => a.degreeX*k

private def expanded : Expr → Terms
  | .c a => [(0,0,a)]
  | .x => [(1,0,1)]
  | .y => [(0,1,1)]
  | .add a b => a.expanded++b.expanded
  | .mul a b => times a.expanded b.expanded
  | .pow a k => termPow a.expanded k

private lemma expand_ev {R : Type*} [CommRing R] (e : Expr) (x y : R) :
    evalTerms e.expanded x y=e.ev x y := by
  induction e <;> simp [expanded,ev,eval_append,eval_times,eval_pow, *]
  all_goals simp [evalTerms]

private lemma expand_mass (e : Expr) : termMass e.expanded=e.bound := by
  induction e <;> simp [expanded,bound,mass_append,mass_times,mass_pow, *]
  all_goals simp [termMass]
private def Fits (t : Terms) (n : ℕ) := ∀ z∈t, z.1≤n

private lemma fits_times {t s : Terms} {a b : ℕ} (ht : Fits t a) (hs : Fits s b) :
    Fits (times t s) (a+b) := by
  intro z hz
  obtain ⟨u,hu,hz'⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz'
  exact Nat.add_le_add (ht u hu) (hs v hv)

private lemma fits_pow {t : Terms} {a : ℕ} (h : Fits t a) (k : ℕ) :
    Fits (termPow t k) (a*k) := by
  induction k with
  | zero => simp [termPow,Fits]
  | succ k ih => simpa [termPow,Nat.mul_succ] using fits_times ih h

private lemma fits (e : Expr) : Fits e.expanded e.degreeX := by
  induction e with
  | c a => simp [expanded,degreeX,Fits]
  | x => simp [expanded,degreeX,Fits]
  | y => simp [expanded,degreeX,Fits]
  | add a b ha hb =>
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact (ha p h).trans (Nat.le_max_left _ _)
    · exact (hb p h).trans (Nat.le_max_right _ _)
  | mul _ _ ha hb => exact fits_times ha hb
  | pow _ k h => exact fits_pow h k

private def pack (s : ℕ) (t : Terms) : Digits := t.map fun z => (z.1+s*z.2.1,z.2.2)

private lemma pack_mass (s : ℕ) (t : Terms) : mass (pack s t)=termMass t := by
  simp [mass,pack,termMass,List.map_map,Function.comp_def]

private lemma pack_at (s : ℕ) (t : Terms) (b : ℤ) :
    linear (pack s t) (b^·)=evalTerms t b (b^s) := by
  induction t with
  | nil => simp [linear,pack,evalTerms]
  | cons p t ih =>
    change _ +linear (pack s t) (b^·)=_+evalTerms t b (b^s)
    rw [ih]
    simp only [Int.cast_id,pow_add,pow_mul]
    ring

private lemma unpack_at {R : Type*} [CommRing R] {s : ℕ} (t : Terms)
    (h : ∀ p∈t, p.1<s) (x y : R) :
    linear (pack s t) (fun k => x^(k%s)*y^(k/s))=evalTerms t x y := by
  induction t with
  | nil => simp [linear,pack,evalTerms]
  | cons p t ih =>
    have hp := h p (List.mem_cons_self ..)
    have hs : 0<s := Nat.zero_lt_of_lt hp
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change (p.2.2:R)*(x^((p.1+s*p.2.1)%s)*y^((p.1+s*p.2.1)/s)) + linear (pack s t) (fun k => x^(k%s)*y^(k/s)) = (p.2.2:R)*x^p.1*y^p.2.1+evalTerms t x y
    rw [ht]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hp,zero_add]
    ring

private lemma forall_zero {R : Type*} [CommRing R] (d : Digits) (B : ℤ) (hb : 0<B)
    (hm : mass d<B) (hz : linear d (B^·)=0) : ∀ f : ℕ→R, linear d f=0 := by
  apply code_zero ((d.map Prod.fst).sum+1) d B _ hb hm hz
  intro z hz
  have hm : z.1∈d.map Prod.fst := List.mem_map_of_mem hz
  exact Nat.lt_succ_of_le (List.le_sum_of_mem hm)

/-- One evaluation verifies any bivariate integer-polynomial identity with the stated bounds. -/
theorem zero_of_encoding {R : Type*} [CommRing R] (e : Expr) (B : ℤ) (s : ℕ) (hs : e.degreeX<s)
    (hb : 0<B) (hm : e.bound<B) (hz : e.ev B (B^s)=0) (x y : R) : e.ev x y=0 := by
  let t := e.expanded
  have hbound : mass (pack s t)<B := by rw [pack_mass,expand_mass];exact hm
  have hcode : linear (pack s t) (B^·)=0 := by rw [pack_at,expand_ev];exact hz
  have hall := forall_zero (R:=R) _ _ hb hbound hcode (fun k => x^(k%s)*y^(k/s))
  rw [unpack_at t (fun p hp => (fits e p hp).trans_lt hs),expand_ev] at hall
  exact hall

private def foldAtPower (N : ℕ) (d : Digits) : Digits :=
  d.map fun q => (q.1%N,q.2*(-1)^(q.1/N))

private theorem foldAtPower_mass (N : ℕ) (d : Digits) : mass (foldAtPower N d)=mass d := by
  simp [mass,foldAtPower,List.map_map,Function.comp_def,abs_mul,abs_pow]

private theorem foldAtPower_at {R : Type*} [CommRing R] (N : ℕ) (d : Digits) (t : R) (ht : t^N = -1) :
    linear (foldAtPower N d) (t^·)=linear d (t^·) := by
  induction d with
  | nil => simp [linear,foldAtPower]
  | cons q d ih =>
    obtain ⟨k,c⟩ := q
    simp only [foldAtPower,List.map_cons,linear,List.sum_cons,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at ih ⊢
    rw [ih,←ht,←pow_mul,show t^k=t^(N*(k/N))*t^(k%N) by rw [←pow_add,Nat.div_add_mod]]
    ring

private theorem foldAtPower_congr (N : ℕ) (d : Digits) (n : ℤ) :
    linear (foldAtPower N d) (n^·) ≡ linear d (n^·) [ZMOD (n^N+1)] := by
  induction d with
  | nil => rfl
  | cons q d ih =>
    obtain ⟨k,c⟩ := q
    have h : (-1:ℤ) ≡ n^N [ZMOD (n^N+1)] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
    have hk := ((h.pow (k/N)).mul_left c).mul_right (n^(k%N))
    rw [←pow_mul,show c*n^(N*(k/N))*n^(k%N)=c*n^k by rw [mul_assoc,←pow_add,Nat.div_add_mod]] at hk
    exact hk.add ih

private theorem foldAtPower_bound {N : ℕ} (hN : 0 < N) (d : Digits) {n : ℤ} (hn : 1 ≤ n) :
    |linear (foldAtPower N d) (n^·)| ≤ mass (foldAtPower N d)*n^(N-1) := by
  induction d with
  | nil => simp [linear,foldAtPower,mass]
  | cons q d ih =>
    obtain ⟨k,c⟩ := q
    simp only [foldAtPower,List.map_cons,linear,List.sum_cons,mass,Int.cast_id,add_mul] at ih ⊢
    apply (abs_add_le ..).trans (add_le_add ?_ ih)
    rw [abs_mul _ (n^_),abs_of_nonneg (pow_nonneg (show 0 ≤ n by omega) (k%N))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by have := Nat.mod_lt k hN;omega : k%N ≤ N-1)) (abs_nonneg _)

private theorem unary_pack_at {K : Type*} [CommRing K] (e : Expr) (v : K) :
    linear (pack 0 e.expanded) (v^·)=e.ev v 1 := by
  dsimp only [pack,linear]
  simp only [zero_mul,add_zero,List.map_map,Function.comp_def]
  rw [←expand_ev e]
  simp [evalTerms]

/-- A small integer expression vanishing modulo n^N+1 vanishes at every N-th root of −1. -/
theorem at_root_of_small {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) (e : Expr) {n : ℤ} (hn : 1 ≤ n)
    (small : e.bound < n) (div : n^N+1∣e.ev n 1) (t : R) (ht : t^N = -1) : e.ev t 1=0 := by
  let d := pack 0 e.expanded
  have mass' : mass (foldAtPower N d)=e.bound := by rw [foldAtPower_mass,show d=_ from rfl,pack_mass,expand_mass]
  have hd := Int.modEq_zero_iff_dvd.mp ((foldAtPower_congr N d n).trans (Int.modEq_zero_iff_dvd.mpr (by change _∣linear (pack 0 e.expanded) _;rwa [unary_pack_at e n])))
  have size := foldAtPower_bound hN d hn
  rw [mass'] at size
  have hi : e.bound*n^(N-1) < n^N+1 := by
    have := mul_lt_mul_of_pos_right small (by positivity : 0<n^(N-1))
    have e : n^N = n*n^(N-1) := by conv_lhs => rw [show N=(N-1)+1 by omega,pow_succ']
    omega
  have zero := Int.eq_zero_of_abs_lt_dvd hd (size.trans_lt hi)
  have all := forall_zero (R:=R) (foldAtPower N d) n (by omega) (mass' ▸ small) zero (t^·)
  rw [foldAtPower_at N d t ht] at all
  exact (unary_pack_at e t).symm.trans all

/-- A small integer expression vanishing modulo n⁷+1 vanishes at every seventh root of −1. -/
theorem at_seventh_root_of_small {R : Type*} [CommRing R] (e : Expr) {n : ℤ} (hn : 1 ≤ n)
    (small : e.bound < n) (div : n^7+1∣e.ev n 1) (t : R) (ht : t^7 = -1) : e.ev t 1=0 :=
  at_root_of_small (by decide) e hn small div t ht

end Expr
end A066023.Kronecker
