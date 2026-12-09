import A066023PairContext
namespace A066023.Kronecker
open _root_.A066023.Kronecker.Expr

/-- ((7k−1)^7+1)/49, whose coefficients are integral. -/
def sevenLinear := univ .x [0,1,-21,245,-1715,7203,-16807,16807]

theorem sevenLinear_eq (k h : ℤ) : 49*sevenLinear.ev k h=(7*k-1)^7+1 := by
  simp [sevenLinear,univ,horner,ev];ring

def sevenCert (v qs : Rows) : Bool :=
  checkZero (subE (polynomial v (.add (.mul (.c 7) .y) (.c (-1))) (.add (.mul (.c 7) .x) (.c (-1))))
    (.mul (.c (7^17)) (localRhs sevenLinear 4 qs))) 640 36

theorem sevenCert_sound {v qs : Rows} (cert : sevenCert v qs=true) (n m h k : ℤ)
    (hn : n+1=7*h) (hm : m+1=7*k) (hd : 7*(n+1)∣m^7+1) :
    7^13*(n+1)^4∣(polynomial v .x .y).ev n m := by
  have e := sevenLinear_eq k h
  have mm : 7*k-1=m := by omega
  have nn : 7*h-1=n := by omega
  rw [mm] at e
  obtain ⟨z,hz⟩ := hd
  have hf : h∣sevenLinear.ev k h := by refine ⟨z,?_⟩;rw [hn] at hz;linarith only [e,hz]
  have hdiv := localRhs_dvd sevenLinear k h h hf (dvd_refl _) 4 qs
  have check := equal_of_check cert k h
  rw [polynomial_comp] at check
  simp only [ev,Int.cast_id] at check
  change (polynomial v .x .y).ev (7*h-1) (7*k-1) = _ at check
  rw [nn,mm] at check
  rw [check,hn,show (7:ℤ)^13*(7*h)^4=7^17*h^4 by ring]
  exact mul_dvd_mul_left _ hdiv

def SevenCompatible (i j H K : ℕ) (c : Core) : Prop :=
  ∃ v qi qj ql cp cm : Rows, ∃ e : List ℕ,
    v.length ≤ 28 ∧ cycloCert v i 13 qi=true ∧ cycloCert v j 13 qj=true ∧
    sevenCert v ql=true ∧ cellCert v cp H K 1=true ∧ cellCert v cm H K (-1)=true ∧
    coreCert v c e=true

structure SevenCandidate (i j : ℕ) where
  n : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  large : 5000 ≤ n
  lower : n < m
  upper : m < n^3
  linN : (7:ℕ)∣n+1
  linM : (7:ℕ)∣m+1
  linear : 7*(n+1) ∣ m^7+1
  factor : Branches.phi (n:ℤ)=7*((u:ℤ)*v)
  coprime : u.Coprime v
  disjoint : (7*(n+1)).Coprime (u*v)
  leftRoot : (u:ℤ)∣(m:ℤ)-(-(-(n:ℤ))^i)
  rightRoot : (v:ℤ)∣(m:ℤ)-(-(-(n:ℤ))^j)

def SevenCandidate.symm {i j : ℕ} (w : SevenCandidate i j) : SevenCandidate j i :=
  {w with u:=w.v, v:=w.u, factor:=by simpa only [mul_comm (w.v:ℤ) (w.u:ℤ)] using w.factor,
          coprime:=w.coprime.symm, disjoint:=by simpa only [Nat.mul_comm w.v w.u] using w.disjoint,
          leftRoot:=w.rightRoot,rightRoot:=w.leftRoot}

theorem SevenCandidate.on_cell {i j H K : ℕ} (w : SevenCandidate i j) {p : ℕ} (hp : p.Prime)
    (cs : List Core) (hs : isolated p cs=true) (hcs : ∀ c∈cs, SevenCompatible i j H K c)
    (hH : 0 < H) (lo : (K:ℤ)*(w.n:ℤ)^3 ≤ H*(w.m:ℤ))
    (hi : (H:ℤ)*(w.m:ℤ) < ((K:ℤ)+1)*(w.n:ℤ)^3) : False := by
  apply isolated_sound hp hs (show 0 < w.n+1 by omega) (m:=w.m+1)
  intro c hc
  obtain ⟨pol,qi,qj,ql,cp,cm,e,len,ci,cj,cl,ap,am,ce⟩ := hcs c hc
  let n : ℤ := w.n
  let m : ℤ := w.m
  let t := (polynomial pol .x .y).ev n m
  have ln : 5000 ≤ n := by dsimp [n];exact_mod_cast w.large
  have hl : n < m := by dsimp [n,m];exact_mod_cast w.lower
  have hr : m < n^3 := by dsimp [n,m];exact_mod_cast w.upper
  obtain ⟨h,hh⟩ := w.linN
  obtain ⟨k,hk⟩ := w.linM
  have lc : 7^13*(n+1)^4 ∣ t := sevenCert_sound cl n m h k
    (by dsimp [n];exact_mod_cast hh) (by dsimp [m];exact_mod_cast hk) (by dsimp [n,m];exact_mod_cast w.linear)
  have huv : (w.u:ℤ)*w.v ∣ Branches.phi n := by rw [show Branches.phi n=_ from w.factor];exact dvd_mul_left ..
  have li : (w.u:ℤ)^13 ∣ t := cycloCert_sound ci n m _ ((dvd_mul_right ..).trans huv) w.leftRoot
  have lj : (w.v:ℤ)^13 ∣ t := cycloCert_sound cj n m _ ((dvd_mul_left ..).trans huv) w.rightRoot
  have lv : ((w.u:ℤ)*w.v)^13 ∣ t := by rw [mul_pow];exact w.coprime.isCoprime.pow.mul_dvd li lj
  have co : IsCoprime (7*(n+1)) ((w.u:ℤ)*w.v) := by simpa [n] using w.disjoint.isCoprime
  have c1 := co.of_mul_left_left
  have c2 := co.of_mul_left_right
  have cv : IsCoprime ((7:ℤ)^13*(n+1)^4) (((w.u:ℤ)*w.v)^13) := c1.pow.mul_left c2.pow
  have dv : (n+1)^4*(Branches.phi n)^13 ∣ t := by
    rw [show Branches.phi n=_ from w.factor,show (n+1)^4*(7*((w.u:ℤ)*w.v))^13=7^13*(n+1)^4*((w.u:ℤ)*w.v)^13 by ring]
    exact cv.mul_dvd lc lv
  have hz := Int.eq_zero_of_abs_lt_dvd dv (bounds_of_cell ap am len ln hH lo hi)
  have hphi : 0 < Branches.phi n := by
    change 0 < Branches.phi (w.n:ℤ);rw [←cycloValue_cast]
    exact_mod_cast (show 0<cycloValue w.n by have := one_lt_cycloValue (by omega : 1<w.n);omega)
  simpa only [Nat.cast_add,Nat.cast_one] using coreCert_sound ce (by omega : 2 ≤ n) hl hr hphi hz

end A066023.Kronecker
