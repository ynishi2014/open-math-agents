import Mathlib

namespace A066023.Parametric
open Polynomial UniqueFactorizationMonoid UniqueFactorizationDomain
noncomputable section
set_option maxHeartbeats 2000000

/-- Multiplicity discarded when only distinct prime factors of a polynomial
are counted. Constants have zero excess. -/
def excess (f : ℚ[X]) : ℕ := f.natDegree - (radical f).natDegree

private theorem radical_degree (f : ℚ[X]) (fz : f≠0) :
    (radical f).natDegree+excess f=f.natDegree := by
  have h := Polynomial.natDegree_le_of_dvd (radical_dvd_self (a:=f)) fz
  unfold excess;omega

/-- Apply the polynomial ABC theorem to a coprime diagonal equation after
seventh powers have been removed from its radical. -/
theorem primitive_seventh_radicals {s r q l : ℚ[X]} (rz : r≠0) (qz : q≠0) (lz : l≠0)
    (sp : 0 < s.natDegree) (cop : IsCoprime (q*r^7) s) (eq : s^7=q*r^7+l) :
    7*s.natDegree+1 ≤ (radical s).natDegree+(radical q).natDegree+
      (radical r).natDegree+(radical l).natDegree := by
  have sz : s≠0 := by rintro rfl;simp at sp
  let a := -(q*r^7)
  let b := s^7
  let c := -l
  have az : a≠0 := neg_ne_zero.mpr (mul_ne_zero qz (pow_ne_zero _ rz))
  have bz : b≠0 := pow_ne_zero _ sz
  have cz : c≠0 := neg_ne_zero.mpr lz
  have sum : a+b+c=0 := by dsimp only [a,b,c];linear_combination eq
  have cp : IsCoprime a b := cop.pow_right.neg_left
  rcases Polynomial.abc az bz cz cp sum with habc|flat
  · have rad : radical (a*b*c) ∣ radical q*radical r*radical s*radical l := by
      have d1 : radical (q*r^7) ∣ radical q*radical r := by
        have tmp : radical (q*r^7) ∣ radical q*radical (r^7) := radical_mul_dvd
        rw [radical_pow r (by decide : 7≠0)] at tmp
        exact tmp
      have d2 : radical (a*b) ∣ (radical q*radical r)*radical s := by
        have tmp : radical (a*b) ∣ radical a*radical b := radical_mul_dvd
        dsimp only [a,b] at tmp
        rw [radical_neg,radical_pow s (by decide : 7≠0)] at tmp
        exact tmp.trans (mul_dvd_mul d1 (dvd_refl (radical s)))
      have tmp : radical (a*b*c) ∣ radical (a*b)*radical c := radical_mul_dvd
      dsimp only [c] at tmp
      rw [radical_neg] at tmp
      exact tmp.trans (mul_dvd_mul d2 (dvd_refl (radical l)))
    have nz : radical q*radical r*radical s*radical l≠0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero radical_ne_zero radical_ne_zero) radical_ne_zero) radical_ne_zero
    have deg := natDegree_le_of_dvd rad nz
    have hb := habc.2.1
    change (s^7).natDegree+1≤_ at hb
    rw [natDegree_pow] at hb
    have upper := natDegree_mul_le (p:=radical q*radical r*radical s) (q:=radical l)
    have middle := natDegree_mul_le (p:=radical q*radical r) (q:=radical s)
    have lower := natDegree_mul_le (p:=radical q) (q:=radical r)
    omega
  · have fb : b.derivative=0 := flat.2.1
    have const := eq_C_of_derivative_eq_zero fb
    have deg := congrArg Polynomial.natDegree const
    change (s^7).natDegree=_ at deg
    rw [natDegree_pow] at deg
    simp only [natDegree_C] at deg
    omega

/-- Full repeated-root correction to the Thue degree gap. Here t is a
common factor, and r,s are the remaining coprime polynomials. -/
theorem degree_gap_ramification {t r s q : ℚ[X]} (tz : t≠0) (rz : r≠0) (sz : s≠0)
    (cop : IsCoprime r s) (pos : 0 < (t*r).natDegree) (rise : (t*r).natDegree < (t*s).natDegree)
    (eq : (t*s)^7-1=((t*r)^7-1)*q) :
    13*(t*r).natDegree+2*t.natDegree+1+excess r+excess s+excess q+excess (s^7-q*r^7)
      ≤ 8*(t*s).natDegree := by
  let g := t*r
  let h := t*s
  let l := s^7-q*r^7
  have gd : g.natDegree=t.natDegree+r.natDegree := natDegree_mul tz rz
  have hd : h.natDegree=t.natDegree+s.natDegree := natDegree_mul tz sz
  change 0 < g.natDegree at pos
  change g.natDegree < h.natDegree at rise
  change h^7-1=(g^7-1)*q at eq
  have sp : 0 < s.natDegree := by omega
  have tall (f : ℚ[X]) (fp : 0 < f.natDegree) : (f^7-1).natDegree=7*f.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,natDegree_pow];omega),natDegree_pow]
  have dg := tall g pos
  have dh := tall h (pos.trans rise)
  have nz (f : ℚ[X]) (fp : 0 < f.natDegree) : f≠0 := by rintro rfl;simp at fp
  have g7 := nz (g^7-1) (by rw [dg];omega)
  have qz : q≠0 := by intro z;rw [z,mul_zero] at eq;rw [eq,natDegree_zero] at dh;omega
  have dq := congrArg Polynomial.natDegree eq
  rw [dh,natDegree_mul g7 qz,dg] at dq
  have qp : 0 < q.natDegree := by omega
  have shifted : t^7*l=1-q := by dsimp [l];dsimp [g,h] at eq;linear_combination eq
  have deg1 : (1-q).natDegree=q.natDegree := natDegree_sub_eq_right_of_natDegree_lt (by simpa using qp)
  have lz : l≠0 := by
    intro z;rw [z,mul_zero] at shifted
    have dz := congrArg Polynomial.natDegree shifted
    rw [deg1,natDegree_zero] at dz;omega
  have dl := congrArg Polynomial.natDegree shifted
  rw [natDegree_mul (pow_ne_zero _ tz) lz,natDegree_pow,deg1] at dl
  have qs : IsCoprime q s := by
    refine ⟨1-g^7,t^7*s^6,?_⟩
    dsimp [h] at eq
    linear_combination eq
  have prim : s^7=q*r^7+l := by dsimp [l];ring
  have ht := primitive_seventh_radicals rz qz lz sp (qs.mul_left cop.pow_left) prim
  have rr := radical_degree r rz
  have rs := radical_degree s sz
  have rq := radical_degree q qz
  have rl := radical_degree l lz
  change 13*g.natDegree+2*t.natDegree+1+excess r+excess s+excess q+excess l ≤ 8*h.natDegree
  omega

/-- Common input-output factors raise the minimum degree by twice their
degree on the left of the inequality. -/
theorem degree_gap_with_gcd {g h : ℚ[X]} (pos : 0 < g.natDegree) (rise : g.natDegree < h.natDegree)
    (div : g^7-1∣h^7-1) :
    13*g.natDegree+2*(GCDMonoid.gcd g h).natDegree+1 ≤ 8*h.natDegree := by
  obtain ⟨q,eq⟩ := div
  let t := GCDMonoid.gcd g h
  let r := g/t
  let s := h/t
  have gn : g≠0 := by rintro rfl;simp at pos
  have hn : h≠0 := by rintro rfl;simp at rise
  have tz : t≠0 := by
    have dt : t∣g := GCDMonoid.gcd_dvd_left .. 
    intro z;rw [z,zero_dvd_iff] at dt;exact gn dt
  have gr : t*r=g := EuclideanDomain.mul_div_cancel' tz (GCDMonoid.gcd_dvd_left ..)
  have hs : t*s=h := EuclideanDomain.mul_div_cancel' tz (GCDMonoid.gcd_dvd_right ..)
  have pn : 0 < (t*r).natDegree := gr.symm ▸ pos
  have rn : (t*r).natDegree < (t*s).natDegree := by rw [gr,hs];exact rise
  have f := degree_gap_ramification tz (left_div_gcd_ne_zero (q:=h) gn) (right_div_gcd_ne_zero (p:=g) hn)
    (isCoprime_div_gcd_div_gcd hn) pn rn (q:=q) (by rw [gr,hs];exact eq)
  change 13*(t*r).natDegree+2*t.natDegree+1+excess r+excess s+excess q+
    excess (s^7-q*r^7) ≤ 8*(t*s).natDegree at f
  rw [gr,hs] at f
  change 13*g.natDegree+2*t.natDegree+1 ≤ 8*h.natDegree
  omega

end
end A066023.Parametric
