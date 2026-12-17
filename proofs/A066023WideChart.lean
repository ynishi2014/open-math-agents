import A066023WideForce

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : WideGrid g h u} (B : WideCluster D)
local notation "S" => CurveModSeven
local notation "K" => CurveResidue

theorem WideCluster.coeff_mem {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V)
    (mem : m ∈ ℚ⟮u⟯) (i : ℕ) : curveIn (V.coeff i) ∈ ℚ⟮u⟯ := by
  have h := curve_scale_mem (W+1) B.origin_mem B.field i
  rw [Polynomial.map_add,Polynomial.map_one,add_sub_cancel_right] at h
  rw [←coeff_map,B.link rep,coeff_C_mul]
  exact mul_mem mem h

theorem WideCluster.deg {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V) :
    V.natDegree ≤ W.natDegree := by
  rw [←natDegree_map_eq_of_injective curveIn_inj V,B.link rep]
  apply (natDegree_C_mul_le ..).trans
  rw [curveScale,natDegree_comp,natDegree_map]
  exact (Nat.mul_le_mul_left W.natDegree (show (C B.origin+C B.scale*X).natDegree ≤ 1 by compute_degree)).trans
    (by rw [mul_one])

structure WideChart (B : WideCluster D) where
  M : B.Model
  mem : M.coeff ∈ ℚ⟮u⟯
  one : (M.poly.map curveRed).coeff (B.group.card+B.k) = 1
  A : B.Output M
  top : Bool
  ch : ∀ i ∈ B.group, A.z i = higherCharacter top i

theorem WideCluster.chart : Nonempty (WideChart B) := by
  obtain ⟨M,mem,one⟩ := B.monic
  obtain ⟨A⟩ := B.output M
  obtain ⟨n,ord⟩ := curve_field_order D.pu B.field B.scale_ne
  obtain ⟨top,s⟩ := B.character ord
  refine ⟨⟨M,mem,one,A,top,fun i hi => ?_⟩⟩
  have q := A.origin i hi
  rw [B.rotated ord,s i hi] at q
  exact (algebraMap F K).injective q.symm

variable {B} (T : WideChart B)
abbrev WideChart.P := B.input T.M
abbrev WideChart.V := T.A.V
abbrev WideChart.U := T.P^D.v
abbrev WideChart.c := curveRed (B.mu T.M)

theorem WideChart.p_shape : T.P.map curveRed = X^(B.group.card+B.k)-X^B.k+C T.c :=
  B.input_shape T.M T.one

theorem WideChart.p_rep : B.Rep g T.M.coeff⁻¹ T.P := B.input_eval T.M

theorem WideChart.p_mem (i) : curveIn (T.P.coeff i) ∈ ℚ⟮u⟯ :=
  B.coeff_mem T.p_rep (inv_mem T.mem) i

theorem WideChart.v_mem (i) : curveIn (T.V.coeff i) ∈ ℚ⟮u⟯ :=
  B.coeff_mem T.A.rep (div_mem (pow_mem (inv_mem T.mem) _)
    (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ u) (one_mem _))) i

theorem WideChart.u_mem (i) : curveIn (T.U.coeff i) ∈ ℚ⟮u⟯ := by
  have rep : B.Rep (g^D.v) (T.M.coeff⁻¹^D.v) T.U := by
    intro x; rw [WideChart.U,eval_pow,map_pow,T.p_rep x,mul_pow,map_pow]
  exact B.coeff_mem rep (pow_mem (inv_mem T.mem) _) i

theorem WideChart.p_degree : T.P.natDegree ≤ 11 := (B.deg T.p_rep).trans D.hi

theorem WideChart.u_degree : T.U.natDegree ≤ 33 := by
  rw [WideChart.U,natDegree_pow]
  exact Nat.mul_le_mul D.slope_le T.p_degree

theorem WideChart.v_degree : T.V.natDegree ≤ 33 :=
  (B.w_degree T.A.rep).2.2.trans (Nat.mul_le_mul_left _ D.hi)

theorem WideChart.u_red_degree :
    (T.U.map curveRed).natDegree = D.v*(B.group.card+B.k) := by
  rw [WideChart.U,Polynomial.map_pow,natDegree_pow]
  exact congrArg (Nat.mul D.v) (B.input_degree T.M)

theorem WideChart.nonunit (nz : B.k ≠ 0) : T.c = 0 := by
  have gt := (B.large_norm T.M).lt_of_ne (fun eq => nz (B.unit_k _ eq.symm))
  rw [WideChart.c,curveRed_zero,WideCluster.mu,curveInt_val,norm_inv]
  exact inv_lt_one_of_one_lt₀ gt

theorem WideChart.row {r : ℕ} (hr : r < 7) (x : ℕ) :
    ∑ k : Fin 5, algebraMap F S (widePower B.group.card T.top (x+k.val))*
        curveMod (T.V.coeff (r+7*k.val)) =
      ∑ k : Fin 5, wideFourier D.pu B.group.card T.top (x+k.val)*curveMod (T.U.coeff (r+7*k.val)) := by
  have div (i) (hi : i ∈ wideIndices B.group.card) :
      X^7-C (algebraMap F S (higherCharacter T.top i)) ∣
        T.V.map curveMod-C (curveMod (curveKappa D.pu i))*(T.U.map curveMod) := by
    have m : i ∈ B.group := by rw [←B.indices] at hi; exact hi
    rw [←T.ch i m,WideChart.U,Polynomial.map_pow]
    exact T.A.fine _ m
  have e := wide_fourier_row D.pu B.group.card T.top
    (natDegree_map_le.trans_lt (T.u_degree.trans_lt (by decide)))
    (natDegree_map_le.trans_lt (T.v_degree.trans_lt (by decide))) div r hr x
  simpa only [coeff_map] using e


end
end A066023.Parametric
