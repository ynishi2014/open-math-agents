import A066023WideData

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

/-- Losing just one copy of each prime divisor is sufficient, even
when some multiplicities are divisible by the residue characteristic. -/
theorem wide_derivative_dvd {K : Type*} [Field K] (P B : K[X]) {n : ℕ}
    (dv : P ∣ B^n) : P ∣ derivative P * B := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ a unit => exact unit.dvd
  | h₃ a p _ hp ih =>
    have db : p ∣ B := hp.dvd_of_dvd_pow ((dvd_mul_right p a).trans dv)
    have da := ih ((dvd_mul_left a p).trans dv)
    rw [derivative_mul,add_mul,mul_assoc p]
    refine dvd_add ?_ (mul_dvd_mul_left _ da)
    obtain ⟨v,hv⟩ := db
    exact ⟨derivative p * v,by rw [hv]; ring⟩

theorem wide_separable_lower {P B : CurveResidue[X]} {w : CurveResidue}
    (nz : derivative P ≠ 0) (nw : w ≠ 0) (nb : B ≠ 0)
    (dv : P^7 + C w*P ∣ B^7) :
    6*P.natDegree < B.natDegree := by
  let Q := P^7 + C w*P
  have pos : 0 < P.natDegree := by
    by_contra! low
    apply nz
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero low),derivative_C]
  have e : derivative Q = C w * derivative P := by
    unfold Q
    rw [derivative_add,derivative_pow,CharP.cast_eq_zero CurveResidue 7,C_0,zero_mul,
      zero_mul,zero_add,derivative_mul,derivative_C,zero_mul,zero_add]
  have nd : derivative Q ≠ 0 := by rw [e]; exact mul_ne_zero (C_ne_zero.mpr nw) nz
  have lb := natDegree_le_of_dvd (wide_derivative_dvd Q B dv) (mul_ne_zero nd nb)
  have ub : (derivative Q).natDegree < P.natDegree := by
    rw [e]
    exact (natDegree_C_mul_le ..).trans_lt (natDegree_derivative_lt pos.ne')
  have deg : Q.natDegree = 7 * P.natDegree := by
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_pow]; omega)
  rw [deg,natDegree_mul nd nb] at lb
  omega

/-- A divisor relation specializes to the residue field after independent
normalizations of the two polynomials. -/
theorem wide_red_divides {P Q : L[X]} {c l a b : L} {A B : CurveO[X]}
    (ln : l ≠ 0) (dv : P ∣ Q) (nq : Q ≠ 0)
    (na : a ≠ 0) (nb : b ≠ 0) (ra : A.map curveRed ≠ 0) (rb : B.map curveRed ≠ 0)
    (pa : curveScale P c l = C a * A.map curveIn)
    (qb : curveScale Q c l = C b * B.map curveIn) :
    A.map curveRed ∣ B.map curveRed := by
  obtain ⟨T,fac⟩ := dv
  have nt : T ≠ 0 := right_ne_zero_of_mul (fac ▸ nq : P*T ≠ 0)
  obtain ⟨M⟩ := disk_models nq c l ln
  obtain ⟨N⟩ := disk_models nt c l ln
  have eq : curveScale Q c l = C (a*N.coeff) * (A*N.poly).map curveIn := by
    rw [fac,curveScale,mul_comp,←curveScale,←curveScale,pa,N.scaled,map_mul,Polynomial.map_mul]
    ring
  have rn : (A*N.poly).map curveRed ≠ 0 := by
    rw [Polynomial.map_mul]; exact mul_ne_zero ra N.nz
  obtain ⟨_,r,_,e⟩ := M.identify nb rb qb
  obtain ⟨_,s,ns,f⟩ := M.identify (mul_ne_zero na N.nonzero) rn eq
  rw [Polynomial.map_mul] at f
  rw [e]
  apply dvd_mul_of_dvd_right
  apply (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.mpr ns).map C)).mp
  rw [←f]
  exact dvd_mul_right _ _

end
end A066023.Parametric
