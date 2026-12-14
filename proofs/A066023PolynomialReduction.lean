import A066023PolynomialFamilies
namespace A066023.Parametric
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev rat := Int.castRingHom ℚ
private abbrev mod7 := Int.castRingHom (ZMod 7)

/-- Rational divisibility specializes modulo seven whenever the divisor
survives reduction. Gauss's lemma transfers its primitive part to ℤ[X]. -/
private theorem mod7_dvd {A B : ℤ[X]} (dv : A.map rat∣B.map rat) (nz : A.map mod7≠0) :
    A.map mod7∣B.map mod7 := by
  have parts := A.eq_C_content_mul_primPart
  have d : A.primPart∣B := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ A.isPrimitive_primPart).mpr
    apply dvd_trans _ dv
    apply Polynomial.map_dvd rat
    exact dvd_of_mul_left_eq _ parts.symm
  have c : mod7 A.content ≠ 0 := by
    intro zero
    apply nz
    conv_lhs => rw [parts]
    rw [Polynomial.map_mul,Polynomial.map_C,zero,C_0,zero_mul]
  rw [parts,Polynomial.map_mul,Polynomial.map_C]
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr c)).mul_left_dvd.mpr (Polynomial.map_dvd mod7 d)

/-- A leading coefficient prime to seven permits this lifting argument even
when the quotient has rational coefficients. -/
theorem rational_linear_good_input {g f : ℤ[X]} (gp : 0<g.natDegree)
    (good : ¬(7:ℤ)∣g.leadingCoeff) (dv : (g^7-1).map rat∣(f^7-1).map rat) :
    (g-1).map rat∣(f-1).map rat := by
  let G := g-1
  have gu : mod7 g.leadingCoeff≠0 := fun h => good ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h)
  have g1 : G.leadingCoeff=g.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (by rw [degree_one];exact natDegree_pos_iff_degree_pos.mp gp)
  have g7 : (g^7-1).leadingCoeff=g.leadingCoeff^7 := by
    rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_pow]
    rw [degree_one];apply natDegree_pos_iff_degree_pos.mp;rw [natDegree_pow];positivity
  have nz : (g^7-1).map mod7≠0 := by
    intro zero
    have c := congrArg (fun p : (ZMod 7)[X] => p.coeff (g^7-1).natDegree) zero
    simp only [coeff_map,coeff_natDegree,coeff_zero,g7,map_pow] at c
    exact pow_ne_zero 7 gu c
  have md := mod7_dvd dv nz
  have powers : (G.map mod7)^7∣((f-1).map mod7)^7 := by
    simpa only [G,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,sub_pow_char,one_pow] using md
  obtain ⟨Q,B,eq⟩ := lift_multiple ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 7≠0)).mp powers)
  have lin : G∣g^7-1 := by simpa [G] using sub_dvd_pow_sub_pow g 1 7
  have d0 := (Polynomial.map_dvd rat lin).trans dv
  have con : G∣f-(1+7*B) := ⟨Q,by linear_combination eq⟩
  have dc := Polynomial.map_dvd rat (con.trans (sub_dvd_pow_sub_pow f (1+7*B) 7))
  have root : G.map rat∣((1+7*B)^7-1).map rat := by
    convert dvd_sub d0 dc using 1
    rw [←Polynomial.map_sub]
    congr 1
    ring
  let W := henselUnit B
  have redw : W.map mod7=1 := by
    simp [W,henselUnit,Polynomial.map_add,Polynomial.map_mul,show (7:(ZMod 7)[X])=0 from CharP.cast_eq_zero _ 7]
  have cp := coprime_good (A:=G) (g1 ▸ gu) redw
  rw [show (1+7*B)^7-1=49*(B*W) by dsimp [W,henselUnit];ring] at root
  simp only [Polynomial.map_mul,Polynomial.map_ofNat] at root
  have bdiv := cp.dvd_of_dvd_mul_right (divide_scalar root)
  rw [eq,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right bdiv _)

/-- No infinite polynomial family of counterexamples can have its input
leading coefficient prime to seven, in any positive degree. -/
theorem finite_good_input_parameters {g f : ℤ[X]} (pos : 0<g.natDegree) (good : ¬(7:ℤ)∣g.leadingCoeff) :
    (interiorParameters g f).Finite := by
  by_contra inf
  obtain ⟨degree,hit⟩ := bounds_of_infinite inf
  have tall : 0<(g^7+1).natDegree := by rw [←C_1,natDegree_add_C,natDegree_pow];positivity
  have nonzero : g^7+1≠0 := by intro e;rw [e,natDegree_zero] at tall;omega
  have div := rational_dvd_of_infinite_eval nonzero hit
  have inj : Function.Injective rat := Int.cast_injective
  have dg := natDegree_map_eq_of_injective inj g
  have df := natDegree_map_eq_of_injective inj f
  let G := (-g).map rat
  let H := (-f).map rat
  have dv : ((-g)^7-1).map rat∣((-f)^7-1).map rat := by
    change (g^7+1).map rat∣(f^7+1).map rat at div
    simpa only [show (-g)^7-1= -(g^7+1) by ring,show (-f)^7-1= -(f^7+1) by ring,Polynomial.map_neg,neg_dvd, dvd_neg] using div
  have lift := rational_linear_good_input (g:=-g) (f:=-f) (by simpa using pos) (by simpa only [leadingCoeff_neg,dvd_neg] using good) dv
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one] at lift dv
  have hd : 0<G.natDegree := by simpa [G,Polynomial.map_neg,dg] using pos
  have sm : H.natDegree≤3*G.natDegree := by simpa [G,H,Polynomial.map_neg,dg,df] using degree
  obtain e|e|e|e := classify_unity_lift hd sm dv lift
  all_goals simp only [G,H,Polynomial.map_neg] at e
  all_goals apply inf;apply finite_trivial
  · left;apply Polynomial.map_injective rat inj;rw [Polynomial.map_neg,Polynomial.map_one];linear_combination -e
  · right;left;exact Polynomial.map_injective rat inj (neg_inj.mp e)
  · right;right;left;apply Polynomial.map_injective rat inj;rw [Polynomial.map_neg,Polynomial.map_pow];linear_combination -e
  · right;right;right;apply Polynomial.map_injective rat inj;rw [Polynomial.map_pow];linear_combination -e
end
end A066023.Parametric
