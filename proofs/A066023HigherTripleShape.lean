import A066023HigherTripleRoot

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

local notation "K" => CurveResidue

private theorem cube_repeat (x y z : F) (a : x ≠ 0) (b : y ≠ 0) (c : z ≠ 0) :
    x^3 = y^3 ∨ x^3 = z^3 ∨ y^3 = z^3 :=
  (by decide : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x^3 = y^3 ∨ x^3 = z^3 ∨ y^3 = z^3) x y z a b c

theorem HigherCluster.triple_shape {M : B.Model} (A : B.Output M)
    (tr : B.group.card = 3) (high : 2 ≤ D.v) :
    ∃ r : F, D.v = 3 ∧ B.k = 0 ∧ (∀ i ∈ B.group, A.z i ≠ r) ∧
      ∃ a : K, a ≠ 0 ∧ (B.input M).map curveRed = C a * (X-C (algebraMap F K r))^3 := by
  let P := (B.input M).map curveRed
  have deg : P.natDegree = 3+B.k := (B.input_degree M).trans (by rw [tr])
  have k := B.extra_bound
  rw [tr] at k
  have kb : B.k ≤ 1 := by have := D.hi; omega
  have le := (B.w_degree A.rep).1
  rw [tr] at le
  have dv : (A.V.map curveRed).natDegree < 14 := by omega
  have dp : (P^D.v).natDegree = D.v*(3+B.k) := by rw [natDegree_pow,deg]
  have small : (P^D.v).natDegree < 14 := by
    have := Nat.mul_le_mul D.slope_le (show 3+B.k ≤ 4 by omega)
    omega
  have large : 7 ≤ (P^D.v).natDegree := by
    by_contra! lt
    have b := B.small_slope A (by rw [tr,←dp]; exact lt)
    rw [tr] at b
    have := D.slope_le
    rcases show D.v = 2 ∨ D.v = 3 by omega with v|v <;> rw [v] at b dp <;> omega
  obtain ⟨r,div⟩ := higher_triple_root tr A.inj small dv large
    (pow_ne_zero _ (B.input_ne M)) A.red
  let t := algebraMap F K r
  have triple : (X-C t)^3 ∣ P := by
    by_contra no
    have n : P ≠ 0 := B.input_ne M
    have u2 := (rootMultiplicity_le_iff n t 2).mpr no
    have up (v : ℕ) : rootMultiplicity t (P^v) ≤ v*2 := by
      induction v with
      | zero => simp
      | succ v ih =>
        rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ n) n),Nat.succ_mul]
        omega
    exact (rootMultiplicity_le_iff (pow_ne_zero D.v n) t 6).mp
      ((up _).trans (by have := D.slope_le; omega)) div
  obtain ⟨R,hr⟩ := triple
  have rn : R ≠ 0 := right_ne_zero_of_mul (hr ▸ (show P ≠ 0 from B.input_ne M))
  have dr : R.natDegree = B.k := by
    rw [hr,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) rn,natDegree_pow,
      natDegree_X_sub_C] at deg
    omega
  have ev (i) (hi : i ∈ B.group) :
      P.eval (algebraMap F K (A.z i)) = curveRed (B.mu M) := by
    unfold P
    rw [←A.origin i hi,eval_map,eval₂_at_apply,HigherCluster.input,eval_add,
      B.vanish M,zero_add,eval_C]
  have diff (i) (hi : i ∈ B.group) : A.z i ≠ r := by
    intro e
    have m := ev i hi
    rw [e,hr,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,
      zero_pow (by decide : 3 ≠ 0),zero_mul] at m
    have p : P = M.poly.map curveRed := by
      unfold P; rw [HigherCluster.input,Polynomial.map_add,Polynomial.map_C,←m,C_0,add_zero]
    have ord := B.simple_root M hi
    rw [A.origin,e,←p] at ord
    apply (rootMultiplicity_le_iff (B.input_ne M) t 1).mp ord
    exact (pow_dvd_pow _ (by decide : 2 ≤ 3)).trans ⟨R,hr⟩
  have z : B.k = 0 := by
    by_contra! non
    have imp (i j) (hi : i ∈ B.group) (hj : j ∈ B.group) (ne : i ≠ j)
        (same : (A.z i-r)^3 = (A.z j-r)^3) : False := by
      have e := (ev i hi).trans (ev j hj).symm
      rw [hr,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
        ←map_sub,←map_pow,←map_sub,←map_pow,same] at e
      have nz : algebraMap F K ((A.z j-r)^3) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F K).injective).mpr (pow_ne_zero _ (sub_ne_zero.mpr (diff j hj)))
      have eq := mul_left_cancel₀ nz e
      have lin : R = C (R.coeff 1)*X+C (R.coeff 0) := by
        ext m
        match m with
        | 0 | 1 => simp
        | m+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < m+2)]
                 simp
      rw [lin,eval_add,eval_mul,eval_C,eval_X,eval_C,eval_add,eval_mul,eval_C,eval_X,eval_C,
        add_left_inj] at eq
      have one : R.coeff 1 ≠ 0 := by
        rw [←show R.natDegree = 1 by omega,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr rn
      exact ne (A.inj hi hj ((algebraMap F K).injective (mul_left_cancel₀ one eq)))
    obtain ⟨i,j,l,hi,hj,hl,ij,il,jl⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < B.group.card)
    exact (cube_repeat _ _ _ (sub_ne_zero.mpr (diff i hi)) (sub_ne_zero.mpr (diff j hj))
      (sub_ne_zero.mpr (diff l hl))).elim (imp i j hi hj ij)
        (Or.rec (imp i l hi hl il) (imp j l hj hl jl))
  rw [z] at dp dr
  refine ⟨r,by have := D.slope_le; omega,z,diff,R.coeff 0,?_,?_⟩
  · rw [←dr,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr rn
  · change P = _
    rw [hr,mul_comm,←eq_C_of_natDegree_eq_zero dr]

end
end A066023.Parametric
