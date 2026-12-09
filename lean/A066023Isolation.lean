import A066023LocalCert
namespace A066023.Kronecker
set_option linter.constructorNameAsVariable false
open _root_.A066023.Kronecker.Expr

structure Core where
  degree : ℕ
  terms : Rows
  deriving Inhabited

def form (X Y : Expr) : ℕ → List ℤ → Expr
  | _, [] => .c 0
  | 0, z::_ => .c z
  | d+1, z::q => .add (.mul (.c z) (.pow X (d+1))) (.mul Y (form X Y d q))

def coreExpr (X Y : Expr) : ℕ → Rows → Expr
  | _, [] => .c 0
  | k, r::l => .add (form X Y k r) (coreExpr X Y (k+1) l)

def formVal {R : Type*} [CommRing R] (a b : R) : ℕ → List ℤ → R
  | _, [] => 0
  | 0, z::_ => z
  | d+1, z::q => z*a^(d+1)+b*formVal a b d q

def normVal {R : Type*} [CommRing R] (g a b : R) : ℕ → Rows → R
  | _, [] => 0
  | k, r::l => formVal a b k r+g*normVal g a b (k+1) l

private theorem form_ev {R : Type*} [CommRing R] (X Y : Expr) (a b : R) (d : ℕ) (r : List ℤ) :
    (form X Y d r).ev a b=formVal (X.ev a b) (Y.ev a b) d r := by
  induction r generalizing d with
  | nil => simp [form,formVal,ev]
  | cons c r ih => cases d <;> simp [form,formVal,ev,ih]

private theorem scaling {R : Type*} [CommRing R] (g a b : R) (d : ℕ) (r : List ℤ) :
    formVal (g*a) (g*b) d r=g^d*formVal a b d r := by
  induction r generalizing d with
  | nil => simp [formVal]
  | cons c r ih =>
    cases d <;> simp [formVal,ih,mul_pow,pow_succ] <;> ring

private theorem core_scale {R : Type*} [CommRing R] (g a b : R) (d : ℕ) (v : Rows) :
    (coreExpr .x .y d v).ev (g*a) (g*b)=g^d*normVal g a b d v := by
  induction v generalizing d with
  | nil => simp [coreExpr,normVal,ev]
  | cons r v ih =>
    simp only [coreExpr,normVal,ev,form_ev,scaling,ih,pow_succ]
    ring

private def harmless (e : List ℕ) : Expr :=
  let X := Expr.add .x (.c (-1))
  let Y := Expr.add .y (.c (-1))
  let factors : List Expr := [X,.x,Y,.y,subE Y X,.add Y (.pow X 2),subE Y (.pow X 3),phi X]
  (factors.zip e).foldr (fun z v => .mul (.pow z.1 z.2) v) (.c 1)

def coreCert (v : Rows) (c : Core) (e : List ℕ) : Bool :=
  checkZero (subE (polynomial v (.add .x (.c (-1))) (.add .y (.c (-1))))
    (.mul (harmless e) (coreExpr .x .y c.degree c.terms))) 512 90

private lemma harmless_ne (n m : ℤ) (hn : 2 ≤ n) (hl : n < m) (hr : m < n^3) (hp : 0 < Branches.phi n)
    (e : List ℕ) : (harmless e).ev (n+1) (m+1)≠0 := by
  have prod (f : List Expr) (e : List ℕ) (hf : ∀ h∈f,h.ev (n+1) (m+1) ≠ 0) :
      ((f.zip e).foldr (fun z v => Expr.mul (.pow z.1 z.2) v) (.c 1)).ev (n+1) (m+1) ≠ 0 := by
    induction f generalizing e with
    | nil => simp [ev]
    | cons a f ih =>
      cases e with
      | nil => simp [ev]
      | cons k e =>
        exact mul_ne_zero (pow_ne_zero _ (hf _ (List.mem_cons_self ..)))
          (ih e (fun z hz => hf z (List.mem_cons_of_mem _ hz)))
  apply prod
  intro h hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [subE,negE,phi,univ,horner,ev] at *
  all_goals first | omega | nlinarith [sq_nonneg n] | (unfold Branches.phi at hp; nlinarith)

theorem coreCert_sound {v : Rows} {c : Core} {e : List ℕ} (h : coreCert v c e=true)
    {n m : ℤ} (hn : 2 ≤ n) (hl : n < m) (hr : m < n^3) (hp : 0 < Branches.phi n)
    (hz : (polynomial v .x .y).ev n m=0) :
    (coreExpr .x .y c.degree c.terms).ev (n+1) (m+1)=0 := by
  have eq := equal_of_check h (n+1) (m+1)
  rw [polynomial_comp] at eq
  simp only [ev,Int.cast_id,add_neg_cancel_right] at eq
  rw [hz] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (harmless_ne n m hn hl hr hp e)

def residueFails (p a b : ℕ) (leading : Bool) (c : Core) : Bool :=
  let val := if leading then formVal (a:ℤ) (b:ℤ) c.degree (c.terms.headD [])
    else normVal (1:ℤ) (a:ℤ) (b:ℤ) c.degree c.terms
  decide (val % (p:ℤ) ≠ 0)

def isolated (p : ℕ) (cs : List Core) : Bool :=
  (List.range p).all fun a => (List.range p).all fun b =>
    (a==0 && b==0) || (cs.any (residueFails p a b false) && cs.any (residueFails p a b true))

private theorem form_congr {p a b u v : ℤ} (ha : a ≡ u [ZMOD p]) (hb : b ≡ v [ZMOD p])
    (d : ℕ) (r : List ℤ) : formVal a b d r ≡ formVal u v d r [ZMOD p] := by
  induction r generalizing d with
  | nil => simp [formVal]
  | cons z r ih =>
    cases d with
    | zero => simp [formVal]
    | succ d => exact ((ha.pow _).mul_left z).add (hb.mul (ih d))

private theorem norm_congr {p g f a b u v : ℤ} (hg : g ≡ f [ZMOD p]) (ha : a ≡ u [ZMOD p])
    (hb : b ≡ v [ZMOD p]) (d : ℕ) (rs : Rows) :
    normVal g a b d rs ≡ normVal f u v d rs [ZMOD p] := by
  induction rs generalizing d with
  | nil => simp [normVal]
  | cons z rs ih => exact (form_congr ha hb d z).add (hg.mul (ih (d+1)))

private theorem zero_norm (a b : ℤ) (d : ℕ) (rs : Rows) :
    normVal 0 a b d rs=formVal a b d (rs.headD []) := by
  cases rs <;> simp [normVal,formVal]

private theorem modular_zero {p : ℕ} (hp : 0 < p) {cs : List Core} (h : isolated p cs=true)
    (a b : ℕ) (leading : Bool) (hz : ∀ c∈cs,
      (if leading then formVal (a:ℤ) (b:ℤ) c.degree (c.terms.headD [])
        else normVal (1:ℤ) (a:ℤ) (b:ℤ) c.degree c.terms) ≡ 0 [ZMOD (p:ℤ)]) : p∣a ∧ p∣b := by
  simp only [isolated,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at h
  specialize h (a%p) (Nat.mod_lt _ hp) (b%p) (Nat.mod_lt _ hp)
  rcases h with hab|⟨hf,ht⟩
  · exact ⟨Nat.dvd_of_mod_eq_zero hab.1,Nat.dvd_of_mod_eq_zero hab.2⟩
  have eq (t : ℕ) : ((t%p:ℕ):ℤ) ≡ (t:ℤ) [ZMOD (p:ℤ)] := by
    exact_mod_cast Nat.mod_modEq t p
  cases leading with
  | false =>
    obtain ⟨c,hc,hv⟩ := hf
    simp only [residueFails,Bool.false_eq_true,if_false,decide_eq_true_eq] at hv
    apply False.elim (hv ?_)
    exact (norm_congr (Int.ModEq.refl 1) (eq a) (eq b) c.degree c.terms).trans (hz c hc)
  | true =>
    obtain ⟨c,hc,hv⟩ := ht
    simp only [residueFails,if_true,decide_eq_true_eq] at hv
    apply False.elim (hv ?_)
    exact (form_congr (eq a) (eq b) c.degree (c.terms.headD [])).trans (hz c hc)

/-- The affine equations force a common factor p; their lowest forms rule it out after division by the gcd. -/
theorem isolated_sound {p n m : ℕ} {cs : List Core} (hp : p.Prime) (h : isolated p cs=true)
    (hn : 0 < n) (hz : ∀ c∈cs,(coreExpr .x .y c.degree c.terms).ev (n:ℤ) (m:ℤ)=0) : False := by
  let g := n.gcd m
  let a := n/g
  let b := m/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hn
  have hn' : g*a=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hm' : g*b=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hco : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hab := modular_zero hp.pos h n m false (by
    intro c hc
    have e := core_scale (1:ℤ) n m c.degree c.terms
    simp only [one_mul,one_pow] at e
    simp only [Bool.false_eq_true,if_false]
    rw [←e,hz c hc])
  have pg : p∣g := Nat.dvd_gcd hab.1 hab.2
  have hpg : (g:ℤ) ≡ 0 [ZMOD (p:ℤ)] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast pg)
  have hh := modular_zero hp.pos h a b true (by
    intro c hc
    have gg : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    have aa : (g:ℤ)*(a:ℤ)=(n:ℤ) := by exact_mod_cast hn'
    have bb : (g:ℤ)*(b:ℤ)=(m:ℤ) := by exact_mod_cast hm'
    have eq := core_scale (g:ℤ) a b c.degree c.terms
    rw [aa,bb,hz c hc] at eq
    have rhs := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ gg)
    simp only [if_pos rfl]
    rw [←zero_norm]
    exact (norm_congr hpg (Int.ModEq.refl _) (Int.ModEq.refl _) c.degree c.terms).symm.trans (by rw [rhs]))
  exact hp.not_dvd_one (hco ▸ Nat.dvd_gcd hh.1 hh.2)

end A066023.Kronecker
