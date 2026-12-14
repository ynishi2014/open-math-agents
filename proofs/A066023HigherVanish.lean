import A066023HigherOutput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {g h : ℚ[X]} {u : L}
variable {D : HigherGrid g h u} (B : HigherCluster D)

/-- A degree bound on the rational quotient controls even a single
residue disk. Roots of the residual factor lie outside all six open disks. -/
theorem HigherCluster.open_vanish (M : B.Model) {W : ℚ[X]} {m : L} {V : CurveO[X]}
    (rep : B.Rep W m V) (dvd : D.J ∣ W)
    (small : W.natDegree < 42+D.J.natDegree)
    (Q : CurveO[X]) (eq : Q.map curveRed = V.map curveRed)
    (ev : ∀ a, Q.eval (B.point B.main_mem a) = 0) : V.map curveRed = 0 := by
  by_contra nz
  obtain ⟨wn,_⟩ := B.red_count rep nz
  have mn : m ≠ 0 := by
    intro z
    have h := B.link rep
    rw [z,C_0,zero_mul] at h
    exact nz (by rw [Polynomial.map_injective curveIn curveIn_inj
      (h.trans (Polynomial.map_zero _).symm),Polynomial.map_zero])
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr wn
  obtain ⟨N⟩ := disk_models ne B.origin B.scale B.scale_ne
  have inside := (N.counts (inv_ne_zero mn) nz (by
    rw [B.link rep,←mul_assoc,←map_mul,inv_mul_cancel₀ mn,C_1,one_mul])).2 (B.point B.main_mem 0)
  rw [B.point_eval,D.at_zero] at inside
  have dv := Polynomial.map_dvd curveRed (curve_local_div (B.point_injective B.main_mem) ev)
  rw [B.pure_factor M curveRed B.main_mem,eq,map_pow (C : CurveResidue →+* CurveResidue[X]),
    ←sub_pow_char] at dv
  have big : 6 < rootMultiplicity (curveRed (B.point B.main_mem 0)) (V.map curveRed) :=
    lt_of_not_ge (fun e => (rootMultiplicity_le_iff nz _ _).mp e dv)
  rw [inside] at big
  have sep (j) (nj : j ≠ B.main) : ‖B.scale‖ ≤ ‖D.c j-D.c B.main‖ := by
    simpa only [D.at_zero] using B.minimum j _ nj
  have empty : curveOpen D.extra (D.c B.main) ‖B.scale‖ = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨mem,lt⟩ := Multiset.mem_filter.mp hx
    rw [norm_sub_rev] at lt
    exact (D.extra_far _ _ sep _ mem).not_gt lt
  obtain ⟨R,rfl⟩ := dvd
  rw [Polynomial.map_mul] at ne
  rw [Polynomial.map_mul,roots_mul ne,curveOpen,Multiset.filter_add,←curveOpen,empty,zero_add,
    ←curveOpen] at big
  rw [natDegree_mul D.nz (right_ne_zero_of_mul wn)] at small
  have := D.open_bound _ _ sep R
  omega

theorem HigherCluster.large_slope (M : B.Model) (high : 5 ≤ D.v) : False := by
  let s := 7-D.v
  have sv : D.v+s = 7 := by unfold s; have := D.slope; omega
  have sp : 0 < s := by unfold s; have := D.slope; omega
  obtain ⟨V,rep,ne,he⟩ := B.h_rep M
  let P := B.input M
  let W := h*g^s-1
  let T := V*P^s-C ((B.mu M)^7)
  have val : B.Rep W (M.coeff⁻¹^7) T := by
    intro x
    unfold W T P
    rw [eval_sub,eval_mul,eval_pow,eval_C,map_sub,map_mul,map_pow,map_pow,rep,B.input_eval,
      map_sub,map_mul,map_pow,map_one,HigherCluster.mu,curveInt_val,mul_pow,
      show M.coeff⁻¹^(7:ℕ) = M.coeff⁻¹^D.v*M.coeff⁻¹^s by rw [←pow_add,sv]]
    ring
  have small : W.natDegree < 42+D.J.natDegree := by
    unfold W
    rw [←C_1,natDegree_sub_C]
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow]
    have e := Nat.mul_le_mul_right g.natDegree (show s ≤ 2 by omega)
    have := D.dh
    have := D.degree
    have := D.hi
    omega
  have jdiv : D.J ∣ W := by
    have f : D.J ∣ g-1 := ⟨D.D,by rw [mul_comm]; exact D.fac⟩
    have fs : D.J ∣ g^s-1 := by simpa using f.trans (sub_dvd_pow_sub_pow g 1 s)
    unfold W
    rw [show h*g^s-1 = (h-1)*g^s+(g^s-1) by ring]
    exact dvd_add (Dvd.dvd.mul_right D.div _) fs
  let r := (curveRoot D.pu)^(B.main.val+1)
  have one : curveRed r = 1 := by
    have base : curveRed (curveRoot D.pu) = 1 := by
      rw [←map_one curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub,map_one]
      exact curve_pi_small D.pu
    unfold r; rw [map_pow,base,one_pow]
  have zero := B.open_vanish M val jdiv small (V*P^s-C (r*(B.mu M)^7)) (by
    unfold T
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_C,
      map_mul,one,one_mul]) (by
      intro a
      rw [eval_sub,eval_mul,eval_pow,eval_C,he,sub_eq_zero]
      change r*_ * ((B.input M).eval _)^s = r*_
      rw [mul_assoc,←pow_add,sv]
      apply congrArg (fun x => r*x)
      apply curveIn_inj
      rw [map_pow,map_pow,B.input_eval,B.point_eval,D.gt,mul_pow,←pow_mul,
        Nat.mul_comm a.val 7,pow_mul,D.pu.pow_eq_one,one_pow,mul_one]
      rfl)
  unfold T P at zero
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    sub_eq_zero] at zero
  have e := congrArg natDegree zero
  rw [natDegree_mul ne (pow_ne_zero _ (B.input_ne M)),natDegree_pow,B.input_degree M,
    natDegree_C] at e
  have two : 2 ≤ B.group.card := B.two
  have := Nat.mul_pos sp (show 0 < B.group.card+B.k by omega)
  omega

end
end A066023.Parametric
