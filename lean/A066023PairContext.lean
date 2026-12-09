import A066023Record
import A066023Totient
import A066023LowPairs
namespace A066023.Kronecker
set_option linter.constructorNameAsVariable false

structure Candidate (i j : ℕ) where
  n : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  large : 5000 ≤ n
  lower : n < m
  upper : m < n^3
  linear : n+1 ∣ m^7+1
  factor : Branches.phi (n:ℤ) = (u:ℤ)*v
  coprime : u.Coprime v
  disjoint : (n+1).Coprime (u*v)
  leftRoot : (u:ℤ) ∣ (m:ℤ)-(-(-(n:ℤ))^i)
  rightRoot : (v:ℤ) ∣ (m:ℤ)-(-(-(n:ℤ))^j)

def Candidate.symm {i j : ℕ} (w : Candidate i j) : Candidate j i where
  n := w.n
  m := w.m
  u := w.v
  v := w.u
  large := w.large
  lower := w.lower
  upper := w.upper
  linear := w.linear
  factor := w.factor.trans (mul_comm ..)
  coprime := w.coprime.symm
  disjoint := by simpa only [Nat.mul_comm w.v w.u] using w.disjoint
  leftRoot := w.rightRoot
  rightRoot := w.leftRoot

theorem Candidate.on_cell {i j H K : ℕ} (w : Candidate i j) {p : ℕ} (hp : p.Prime)
    (cs : List Core) (hs : isolated p cs=true) (hcs : ∀ c∈cs, Compatible i j H K c)
    (hH : 0<H) (lo : (K:ℤ)*(w.n:ℤ)^3 ≤ H*(w.m:ℤ))
    (hi : (H:ℤ)*(w.m:ℤ)<((K:ℤ)+1)*(w.n:ℤ)^3) : False := by
  apply isolated_sound hp hs (show 0 < w.n+1 by omega) (m:=w.m+1)
  intro c hc
  obtain ⟨pol,qi,qj,ql,cp,cm,e,len,ci,cj,cl,ap,am,ce⟩ := hcs c hc
  let n : ℤ := w.n
  let m : ℤ := w.m
  let t := (polynomial pol .x .y).ev n m
  have ln : 5000 ≤ n := by dsimp [n];exact_mod_cast w.large
  have hl : n < m := by dsimp [n,m];exact_mod_cast w.lower
  have hr : m < n^3 := by dsimp [n,m];exact_mod_cast w.upper
  have lc : (n+1)^4 ∣ t := linearCert_sound cl n m (n+1)
    (by dsimp [n,m];exact_mod_cast w.linear) (dvd_refl _)
  have li : (w.u:ℤ)^13 ∣ t := cycloCert_sound ci n m _ (by rw [show Branches.phi n=_ from w.factor];exact dvd_mul_right ..) w.leftRoot
  have lj : (w.v:ℤ)^13 ∣ t := cycloCert_sound cj n m _ (by rw [show Branches.phi n=_ from w.factor];exact dvd_mul_left ..) w.rightRoot
  have cv : (Branches.phi n)^13 ∣ t := by
    rw [show Branches.phi n=_ from w.factor,mul_pow]
    exact w.coprime.isCoprime.pow.mul_dvd li lj
  have cg : IsCoprime (n+1) (Branches.phi n) := by
    rw [show Branches.phi n=_ from w.factor]
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using w.disjoint.isCoprime
  have dv : (n+1)^4*(Branches.phi n)^13 ∣ t := cg.pow.mul_dvd lc cv
  have small := bounds_of_cell ap am len ln hH lo hi
  have hz : t=0 := Int.eq_zero_of_abs_lt_dvd dv small
  have hphi : 0 < Branches.phi n := by
    change 0 < Branches.phi (w.n:ℤ)
    rw [←cycloValue_cast]
    exact_mod_cast (show 0<cycloValue w.n by have := one_lt_cycloValue (by omega : 1<w.n);omega)
  simpa only [Nat.cast_add,Nat.cast_one] using coreCert_sound ce (by omega : 2≤n) hl hr hphi hz

theorem Candidate.not_low {i j : Fin 4} (hij : i<j) (w : Candidate i.val j.val) : False := by
  have ev (q : Fin 4) : LowPairs.r (w.n:ℤ) q = -(-(w.n:ℤ))^q.val := by
    fin_cases q <;> simp [LowPairs.r] <;> ring
  apply LowPairs.no_pair (by have := w.large;omega) w.lower w.upper i j hij
  rw [w.factor,ev,ev]
  exact mul_dvd_mul w.leftRoot w.rightRoot
end A066023.Kronecker
