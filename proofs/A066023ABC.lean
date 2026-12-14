import Mathlib

namespace A066023.ABC
open UniqueFactorizationMonoid
noncomputable section

/-- The usual integer abc inequality with epsilon = 1 / t, raised to the
t-th power and rounded up to an integer constant. The coprime arguments
are one summand and the sum. -/
def Hypothesis : Prop :=
  ∀ t : ℕ, 0 < t → ∃ C : ℕ, ∀ A B Z : ℕ, 0 < A → 0 < B → A+B=Z →
    A.Coprime Z → Z^t ≤ C*(radical (A*B*Z))^(t+1)

structure Primitive (n m : ℕ) where
  g : ℕ
  r : ℕ
  s : ℕ
  q : ℕ
  l : ℕ
  gcd_eq : g=Nat.gcd n m
  input_eq : n=g*r
  output_eq : m=g*s
  g_pos : 0 < g
  r_pos : 0 < r
  s_pos : 0 < s
  q_pos : 0 < q
  l_pos : 0 < l
  primitive_eq : q*r^7+l=s^7
  quotient_eq : g^7*l+1=q
  coprime : (q*r^7).Coprime (s^7)

theorem exists_primitive {n m : ℕ} (hn : 0 < n) (lt : n < m) (dvd : n^7+1∣m^7+1) :
    Nonempty (Primitive n m) := by
  obtain ⟨q,eq⟩ := dvd
  let g := Nat.gcd n m
  let r := n/g
  let s := m/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left m hn
  have nr : n=g*r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have ms : m=g*s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have rp : 0 < r := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at nr;omega)
  have sp : 0 < s := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at ms;omega)
  have qp : 1 < q := by
    have h := Nat.pow_lt_pow_left lt (by decide : 7≠0)
    by_contra! le
    have q1 := Nat.mul_le_mul_left (n^7+1) le
    rw [Nat.mul_one,←eq] at q1
    omega
  have scale : g^7*s^7+1=g^7*(q*r^7)+q := by
    rw [nr,ms,mul_pow,mul_pow] at eq
    calc
      _ = (g^7*r^7+1)*q := eq
      _ = _ := by ring
  have gt : q*r^7 < s^7 := by
    by_contra! le
    have sz := Nat.mul_le_mul_left (g^7) le
    omega
  let l := s^7-q*r^7
  have lp : 0 < l := Nat.sub_pos_of_lt gt
  have prim : q*r^7+l=s^7 := Nat.add_sub_of_le gt.le
  have lid : g^7*l+1=q := by rw [←prim,Nat.mul_add] at scale;omega
  have rs : r.Coprime s := Nat.coprime_div_gcd_div_gcd gp
  have qs : q.Coprime s := by
    have cm : (m^7+1).Coprime m := by
      rw [show m^7+1=1+m^6*m by ring,Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have qd : q∣m^7+1 := eq ▸ dvd_mul_left _ _
    exact (cm.coprime_dvd_left qd).coprime_dvd_right ⟨g,by rw [ms,Nat.mul_comm g]⟩
  exact ⟨⟨g,r,s,q,l,rfl,nr,ms,gp,rp,sp,by omega,lp,prim,lid,(qs.mul_left (rs.pow_left 7)).pow_right 7⟩⟩

/-- An unconditional bound for the radical of the exact primitive abc
triple associated to any admissible pair. -/
theorem radical_bound {n m : ℕ} (d : Primitive n m) :
    n^13*d.g^9*radical ((d.q*d.r^7)*d.l*d.s^7) ≤ m^15 := by
  have rad : radical ((d.q*d.r^7)*d.l*d.s^7) ∣ d.q*d.r*d.l*d.s := by
    have qr : radical (d.q*d.r^7) ∣ d.q*d.r := by
      have a : radical (d.q*d.r^7) ∣ radical d.q*radical (d.r^7) := radical_mul_dvd
      rw [radical_pow d.r (by decide : 7≠0)] at a
      exact a.trans (mul_dvd_mul radical_dvd_self radical_dvd_self)
    have l : radical ((d.q*d.r^7)*d.l) ∣ (d.q*d.r)*d.l :=
      (show radical ((d.q*d.r^7)*d.l) ∣ radical (d.q*d.r^7)*radical d.l from radical_mul_dvd).trans
        (mul_dvd_mul qr radical_dvd_self)
    have a : radical ((d.q*d.r^7)*d.l*d.s^7) ∣ radical ((d.q*d.r^7)*d.l)*radical (d.s^7) := radical_mul_dvd
    rw [radical_pow d.s (by decide : 7≠0)] at a
    exact a.trans (mul_dvd_mul l radical_dvd_self)
  have raw := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos d.q_pos d.r_pos) d.l_pos) d.s_pos) rad
  have kp : d.g^7*d.l≤d.q := by have := d.quotient_eq;omega
  have pn : d.q*d.r^7≤d.s^7 := by have := d.primitive_eq;omega
  calc
    _ ≤ n^13*d.g^9*(d.q*d.r*d.l*d.s) := Nat.mul_le_mul_left _ raw
    _ = d.g^15*d.s*(d.r^7*d.r^7*d.q)*(d.g^7*d.l) := by nth_rw 1 [d.input_eq];ring
    _ ≤ d.g^15*d.s*(d.r^7*d.r^7*d.q)*d.q := Nat.mul_le_mul_left _ kp
    _ = d.g^15*d.s*(d.q*d.r^7)^2 := by ring
    _ ≤ d.g^15*d.s*(d.s^7)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pn 2)
    _ = m^15 := by
      conv_rhs => rw [d.output_eq]
      ring

theorem conditional_height (abc : Hypothesis) (t : ℕ) (ht : 0 < t) :
    ∃ C : ℕ, ∀ n m : ℕ, 0 < n → n < m → n^7+1∣m^7+1 →
      n^(13*(t+1))*(Nat.gcd n m)^(2*t+9) ≤ C*m^(8*t+15) := by
  obtain ⟨C,abc⟩ := abc t ht
  refine ⟨C,?_⟩
  intro n m hn lt dvd
  obtain ⟨d⟩ := exists_primitive hn lt dvd
  let R := radical ((d.q*d.r^7)*d.l*d.s^7)
  have triple := abc (d.q*d.r^7) d.l (d.s^7) (Nat.mul_pos d.q_pos (Nat.pow_pos d.r_pos)) d.l_pos
    d.primitive_eq d.coprime
  change (d.s^7)^t ≤ C*R^(t+1) at triple
  have rb : n^13*d.g^9*R ≤ m^15 := radical_bound d
  have mp : 0 < m^(7*t) := Nat.pow_pos (lt_trans hn lt)
  apply Nat.le_of_mul_le_mul_right (c:=m^(7*t)) _ mp
  calc
    _ = (n^13*d.g^9)^(t+1)*(d.s^7)^t := by
      rw [←d.gcd_eq]
      conv_lhs => rhs;rw [d.output_eq,mul_pow]
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
      rw [show 9*(t+1)=2*t+9+7*t by omega,pow_add]
      ring
    _ ≤ (n^13*d.g^9)^(t+1)*(C*R^(t+1)) := Nat.mul_le_mul_left _ triple
    _ = C*(n^13*d.g^9*R)^(t+1) := by rw [mul_pow];ring
    _ ≤ C*(m^15)^(t+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rb _)
    _ = _ := by rw [←pow_mul,show 15*(t+1)=8*t+15+7*t by omega,pow_add];ring

end
end A066023.ABC
