import A066023WidePeak

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} {B : WideCluster D} (E : WideOpening B)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

def WideOpening.atCoeff (m : L) (W : ℚ[X]) (i : ℕ) :=
  m*(curveScale (W.map (algebraMap ℚ L)) B.origin E.radius).coeff i

theorem WideOpening.at_sub (m : L) (V W : ℚ[X]) (i : ℕ) :
    E.atCoeff m (V-W) i = E.atCoeff m V i-E.atCoeff m W i := by
  rw [WideOpening.atCoeff,Polynomial.map_sub,curveScale,sub_comp,coeff_sub,mul_sub]; rfl

theorem WideOpening.at_rep {m : L} {W : ℚ[X]} {V : CurveO[X]} (rep : B.Rep W m V) (i) :
    ‖E.atCoeff m W i‖ = ‖curveIn (V.coeff i)‖*‖E.t‖^i := by
  rw [WideOpening.atCoeff,WideOpening.radius,norm_mul,wide_at_scale,←mul_assoc,←norm_mul,
    ←coeff_map,B.link rep,coeff_C_mul]

theorem WideOpening.peak {m : L} {W : ℚ[X]} (nz : W ≠ 0) {d : ℕ}
    (small : ∀ i < d, ‖E.atCoeff m W i‖ < ‖E.atCoeff m W d‖) :
    d ≤ (insideRoots (W.map (algebraMap ℚ L)).roots B.origin ‖E.radius‖).card := by
  obtain ⟨N⟩ := disk_models ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr nz)
    B.origin E.radius E.ne
  rw [←N.closed]
  by_contra! lt
  have h := small _ lt
  rw [WideOpening.atCoeff,WideOpening.atCoeff,norm_mul,norm_mul,wide_peak N rfl] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left (wide_at_le N d) (norm_nonneg _))

theorem WideOpening.compare {m : L} {W R : ℚ[X]} {V : CurveO[X]} (rep : B.Rep W m V)
    (nz : R ≠ 0) {d : ℕ} (high : ∀ i < d, ‖curveIn (V.coeff i)‖*‖E.t‖^i <
      ‖curveIn (V.coeff d)‖*‖E.t‖^d)
    (err : ∀ i, ‖E.atCoeff m (W-R) i‖ < ‖curveIn (V.coeff d)‖*‖E.t‖^d) :
    d ≤ (insideRoots (R.map (algebraMap ℚ L)).roots B.origin ‖E.radius‖).card := by
  apply E.peak (m := m) nz
  intro i hi
  have rel (j) := E.at_sub m W R j
  have sm := high i hi
  rw [←E.at_rep rep i,←E.at_rep rep d] at sm
  have e1 := err i
  have e2 := err d
  rw [←E.at_rep rep d] at e1 e2
  have y := wide_sub_small sm e1
  rw [rel,sub_sub_cancel] at y
  apply y.trans_le
  have x := curve_ultra (E.atCoeff m W d) (E.atCoeff m R d) 0
  rw [sub_zero,sub_zero,←rel] at x
  exact (le_max_iff.mp x).resolve_left e2.not_ge

theorem WideOpening.input_power (N : DiskModel D.basePoly B.origin E.radius)
    (ge : 1 ≤ ‖N.coeff‖) (m : L) (j i : ℕ) :
    ‖E.atCoeff m (g^j) i‖ ≤ ‖m‖ * ‖N.coeff‖^j := by
  let a := curveInt (N.coeff⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ ge)
  have e : curveScale (g.map (algebraMap ℚ L)) B.origin E.radius =
      C N.coeff*(N.poly+C a).map curveIn := by
    rw [Polynomial.map_add,Polynomial.map_C,mul_add,←N.scaled,curveInt_val,←map_mul,
      mul_inv_cancel₀ N.nonzero,C_1]
    unfold curveScale WideData.basePoly; rw [sub_comp,one_comp,sub_add_cancel]
  rw [WideOpening.atCoeff,Polynomial.map_pow,curveScale,pow_comp,←curveScale,e,mul_pow,←map_pow,
    ←Polynomial.map_pow,coeff_C_mul,coeff_map,norm_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (curveIn_bound _))
    (norm_nonneg _)


end
end A066023.Parametric
