import A066023LocalCert

namespace A066023.Kronecker
open _root_.A066023.Kronecker.Expr
set_option linter.constructorNameAsVariable false

def univNatEval (x : ℤ) (q : List ℤ) : ℤ := q.foldr (fun c s => c+x*s) 0
def positiveSuffix (q : List ℤ) : Bool × ℤ :=
  q.foldr (fun c ⟨ok,s⟩ => let v := c+5000*s; (ok && decide (0 ≤ v),v)) (true,0)

private theorem univ_eq {R : Type*} [CommRing R] (q : List ℤ) (f : Expr) (a b : R) :
    (univ f q).ev a b=q.foldr (fun (c : ℤ) v => (c:R)+f.ev a b*v) 0 := by
  simp [univ,horner_ev,List.foldr_map,ev]

private theorem suffix_bound (q : List ℤ) (h : (positiveSuffix q).1=true) (x y : ℚ) (hx : 5000≤x) :
    0≤(positiveSuffix q).2 ∧ ((positiveSuffix q).2:ℚ) ≤ (univ .x q).ev x y := by
  induction q with
  | nil => simp [positiveSuffix,univ,horner,ev]
  | cons c q ih =>
    simp only [positiveSuffix,List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hn,he⟩ := ih h.1
    refine ⟨h.2,?_⟩
    rw [univ_eq] at he ⊢
    change ((c+5000*(positiveSuffix q).2:ℤ):ℚ) ≤ c+x*_
    push_cast
    apply add_le_add_right
    exact mul_le_mul hx he (by exact_mod_cast hn) (by linarith)

def positiveRows (q : Rows) : Bool :=
  q.all (fun r => (positiveSuffix r).1) && decide (0<(positiveSuffix (q.headD [])).2)

theorem positiveRows_sound {q : Rows} (hq : positiveRows q=true) {x y : ℚ}
    (hx : 5000 ≤ x) (hy : 0≤y) : 0 < (polynomial q .x .y).ev x y := by
  simp only [positiveRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hq
  have bound (v : Rows) (hv : ∀ r∈v, (positiveSuffix r).1=true) : 0 ≤ (polynomial v .x .y).ev x y := by
    induction v with
    | nil => simp [polynomial,horner,ev]
    | cons r v ih =>
      have h := suffix_bound r (hv r (List.mem_cons_self ..)) x y hx
      have hh : 0 ≤ (univ .x r).ev x y := le_trans (by exact_mod_cast h.1) h.2
      have htail := ih (fun r' hr => hv r' (List.mem_cons_of_mem _ hr))
      simp only [polynomial,horner_ev,List.foldr_map,ev] at htail ⊢
      exact add_nonneg hh (mul_nonneg hy htail)
  cases q with
  | nil => simp [positiveSuffix] at hq
  | cons c q =>
    have h := suffix_bound c (hq.1 c (List.mem_cons_self ..)) x y hx
    have h' : (0:ℚ) < (positiveSuffix c).2 := by exact_mod_cast hq.2
    have ht := bound q (fun r hr => hq.1 r (List.mem_cons_of_mem _ hr))
    simp only [polynomial,horner_ev,List.foldr_map,List.foldr_cons,ev] at ht ⊢
    exact add_pos_of_pos_of_nonneg (h'.trans_le h.2) (mul_nonneg hy ht)

def numerator (v : Rows) (H K : ℕ) (sign : ℤ) : Expr :=
  let d := cellDen H
  .add (.mul (G .x 4 13) (.pow d 27))
    (.mul (.c sign) (homog .x (.mul (.pow .x 3) (cellNum K)) d 27 v))

def cellCert (v cert : Rows) (H K : ℕ) (sign : ℤ) : Bool :=
  positiveRows cert && checkZero (subE (numerator v H K sign) (polynomial cert .x .y))

theorem cellCert_sound {v c : Rows} {H K : ℕ} {sign : ℤ} (h : cellCert v c H K sign=true)
    {x y : ℚ} (hx : 5000≤x) (hy : 0≤y) : 0<(numerator v H K sign).ev x y := by
  simp only [cellCert,Bool.and_eq_true] at h
  rw [equal_of_check h.2]
  exact positiveRows_sound h.1 hx hy


theorem homog_value {R : Type*} [Field R] (v : Rows) (n : ℕ) (hv : v.length ≤ n+1)
    (X A D : Expr) (a b : R) (hd : D.ev a b≠0) :
    (homog X A D n v).ev a b = (D.ev a b)^n *
      (polynomial v .x .y).ev (X.ev a b) (A.ev a b / D.ev a b) := by
  have hu (row : List ℤ) : (univ X row).ev a b =
      (univ .x row).ev (X.ev a b) (A.ev a b / D.ev a b) := by simp [univ_eq,ev]
  induction v generalizing n with
  | nil => simp [homog,polynomial,horner,ev]
  | cons r v ih =>
    cases v with
    | nil => simp [homog,polynomial,horner,ev,hu,mul_comm]
    | cons s v =>
      cases n with
      | zero => simp at hv
      | succ n =>
        have hlen : (s::v).length ≤ n+1 := by simpa using hv
        have hrec := ih n hlen
        change (univ X r).ev a b*D.ev a b^(n+1)+A.ev a b*(homog X A D n (s::v)).ev a b=_
        rw [hrec,hu]
        simp only [polynomial,horner_ev,List.foldr_map,List.foldr_cons,ev]
        field_simp
        ring

theorem bounds_of_cell {v cp cm : Rows} {H K : ℕ} (h1 : cellCert v cp H K 1=true)
    (h2 : cellCert v cm H K (-1)=true) (len : v.length ≤ 28) {n m : ℤ} (hn : 5000≤n)
    (Hpos : 0<H) (lo : (K:ℤ)*n^3 ≤ H*m) (hi : (H:ℤ)*m < ((K:ℤ)+1)*n^3) :
    |(polynomial v .x .y).ev n m| < (n+1)^4*(Branches.phi n)^13 := by
  let a : ℚ := n
  let b : ℚ := m
  let g : ℚ := H
  let k : ℚ := K
  let w := g*b - k*a^3
  let u := (k+1)*a^3-g*b
  have ha : 5000 ≤ a := by dsimp [a];exact_mod_cast hn
  have hg : 0<g := by dsimp [g];exact_mod_cast Hpos
  have hw : 0≤w := sub_nonneg.mpr (by dsimp [k,g,a,b];exact_mod_cast lo)
  have hu : 0<u := sub_pos.mpr (by dsimp [k,g,a,b];exact_mod_cast hi)
  let t := w/u
  have ht : 0≤t := div_nonneg hw hu.le
  have dpos : 0<(cellDen H).ev a t := by
    simp only [cellDen,ev,Int.cast_natCast,Int.cast_one]
    exact mul_pos hg (by linarith)
  have rho : ((Expr.mul (.pow .x 3) (cellNum K)).ev a t) / (cellDen H).ev a t = b := by
    change a^3*((K:ℚ)+((K+1:ℕ):ℚ)*t)/((H:ℚ)*(1+t))=b
    push_cast
    change a^3*(k+(k+1)*t)/(g*(1+t))=b
    rw [div_eq_iff (show g*(1+t)≠0 from dpos.ne')]
    dsimp only [t]
    field_simp [hu.ne']
    dsimp only [w,u]
    ring
  have val (sign : ℤ) : (numerator v H K sign).ev a t =
      (cellDen H).ev a t ^27 *
      ((a+1)^4*(a^6-a^5+a^4-a^3+a^2-a+1)^13+(sign:ℚ)*(polynomial v .x .y).ev a b) := by
    simp only [numerator,ev]
    rw [homog_value v 27 len _ _ _ a t dpos.ne',rho]
    simp [G,ev,phi_ev]
    ring
  have upper := cellCert_sound h2 ha ht
  have lower := cellCert_sound h1 ha ht
  rw [val] at upper lower
  have hg0 := pow_pos dpos 27
  have l := pos_of_mul_pos_right lower hg0.le
  have h := pos_of_mul_pos_right upper hg0.le
  have castpoly (e : Expr) : ((e.ev n m:ℤ):ℚ)=e.ev a b := by
    induction e <;> simp [ev,a,b, *]
  have hQ : |(polynomial v .x .y).ev a b| < (a+1)^4*(a^6-a^5+a^4-a^3+a^2-a+1)^13 := by
    apply abs_lt.mpr
    norm_num at h l
    constructor <;> linarith
  rw [←castpoly] at hQ
  dsimp [a] at hQ
  unfold Branches.phi
  exact_mod_cast hQ

end A066023.Kronecker
