import A066023CurveField

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

local notation "F" => ZMod 7
local notation "R" => CurveModSeven

instance curvePrimeAlgebra : Algebra F R := ZMod.algebra R 7
instance curveRedAlgebra : Algebra F CurveResidue := ZMod.algebra CurveResidue 7

def curveRoot {u : L} (pu : IsPrimitiveRoot u 7) : CurveO :=
  curveInt u ((pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : 7 ≠ 0)).mp
    (by rw [←norm_pow,pu.pow_eq_one,norm_one,one_pow])).le

theorem curve_nil_index {u : L} (pu : IsPrimitiveRoot u 7) (n : ℕ) :
    (curveMod (curveRoot pu)-1)^n = 0 ↔ 6 ≤ n := by
  rw [←map_one curveMod,←map_sub,←map_pow,curveMod_zero,map_pow,map_sub,map_one,
    norm_pow,←curve_pi_norm pu]
  exact (pow_right_strictAnti₀ (curve_pi_pos pu) (curve_pi_small pu)).le_iff_ge

/-- Over the prime field, evaluation at the reduced root is injective in
degrees below six, even though the codomain has zero divisors. -/
theorem curve_mod_faithful {u : L} (pu : IsPrimitiveRoot u 7)
    (P : F[X]) (d : P.natDegree < 6)
    (zero : aeval (curveMod (curveRoot pu)) P = 0) : P = 0 := by
  by_contra ne
  obtain ⟨Q,eq,nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P ne 1
  have bound := natDegree_le_of_dvd (pow_rootMultiplicity_dvd P 1) ne
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at bound
  have unit : IsUnit (Q.eval 1) := isUnit_iff_ne_zero.mpr (fun e => nd (dvd_iff_isRoot.mpr e))
  let z := curveMod (curveRoot pu)
  have nil : (z-1)^6 = 0 := (curve_nil_index pu 6).mpr le_rfl
  obtain ⟨a,b,bez⟩ := (curve_coprime_unit_eval Q 1 unit).pow_left (m := 6)
  have inv := congrArg (aeval z) bez
  simp only [map_add,map_mul,map_pow,map_sub,aeval_X,map_one,nil,
    mul_zero,zero_add] at inv
  have nz : (z-1)^(rootMultiplicity 1 P) ≠ 0 :=
    (curve_nil_index pu _).not.mpr (by omega)
  rw [eq,map_mul,map_pow,map_sub,aeval_X,aeval_C,map_one] at zero
  apply nz
  calc
    _ = (z-1)^(rootMultiplicity 1 P) * (aeval z b * aeval z Q) := by rw [inv,mul_one]
    _ = aeval z b * ((z-1)^(rootMultiplicity 1 P) * aeval z Q) := by ring
    _ = 0 := by unfold z; rw [zero,mul_zero]

def kappaPoly (i : Fin 6) : F[X] := ∑ j ∈ Finset.range (i.val+1), X^j

theorem kappaPoly_coeff (i : Fin 6) (n : ℕ) :
    (kappaPoly i).coeff n = if n ≤ i.val then 1 else 0 := by
  simp [kappaPoly,coeff_X_pow]

theorem kappaPoly_degree (i : Fin 6) : (kappaPoly i).natDegree = i.val := by
  exact natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => by simp [kappaPoly_coeff,hn.not_ge]))
    (by simp [kappaPoly_coeff])

def curveKappa {u : L} (pu : IsPrimitiveRoot u 7) (i : Fin 6) : CurveO :=
  ∑ j ∈ Finset.range (i.val+1), (curveRoot pu)^j

theorem curveKappa_val {u : L} (pu : IsPrimitiveRoot u 7) (i : Fin 6) :
    curveIn (curveKappa pu i) = (u^(i.val+1)-1)/(u-1) := by
  apply (eq_div_iff (sub_ne_zero.mpr (pu.ne_one (by decide)))).mpr
  unfold curveKappa
  rw [map_sum]
  simp only [map_pow,show curveIn (curveRoot pu) = u from rfl]
  exact geom_sum_mul u _

theorem curveKappa_mod {u : L} (pu : IsPrimitiveRoot u 7) (i : Fin 6) :
    curveMod (curveKappa pu i) = aeval (curveMod (curveRoot pu)) (kappaPoly i) := by
  simp [curveKappa,kappaPoly]

theorem curveKappa_red {u : L} (pu : IsPrimitiveRoot u 7) (i : Fin 6) :
    curveRed (curveKappa pu i) = i.val + 1 := by
  have one : curveRed (curveRoot pu) = 1 := by
    rw [←map_one curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub,map_one]
    exact curve_pi_small pu
  simp [curveKappa,one]

end
end A066023.Parametric
