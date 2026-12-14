import A066023CurveTwoPoints

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {u c l : L} {g h : ℚ[X]} {pu : IsPrimitiveRoot u 7}

theorem CurveExpansion.fiber (E : CurveExpansion pu g c l) {z : CurveO} {m : ℕ}
    (hz : aeval (c+l*curveIn z) g = u^m) :
    curveIn (E.a*z^7+curveUniform pu*E.Q.eval z) = (u^m-1)/(u-1) := by
  apply (eq_div_iff (sub_ne_zero.mpr (pu.ne_one (by decide)))).mpr
  rw [mul_comm,←E.eq,hz]

theorem CurveExpansion.red (E : CurveExpansion pu g c l) {z : CurveO} {m : ℕ}
    (hz : aeval (c+l*curveIn z) g = u^m) :
    curveRed E.a * curveRed z ^ 7 = (m:CurveResidue) := by
  have r := (curve_residue_power pu m).red
  have link : curveInt _ (curve_residue_power pu m).le =
      E.a*z^7+curveUniform pu*E.Q.eval z := curveIn_inj (E.fiber hz).symm
  rw [link,map_add,map_mul,map_mul,curveUniform_red,zero_mul,add_zero,map_pow,map_natCast] at r
  exact r

theorem CurveExpansion.residue (E : CurveExpansion pu g c l)
    (ev : aeval (c+l) g = u) {z : CurveO} {m : ℕ}
    (hz : aeval (c+l*curveIn z) g = u^m) :
    curveRed z = (m:CurveResidue) := by
  have e := E.red (z := 1) (m := 1) (by rw [map_one,mul_one,ev,pow_one])
  rw [map_one,one_pow,mul_one,Nat.cast_one] at e
  have r := E.red hz
  rw [e,one_mul] at r
  apply sub_eq_zero.mp
  by_contra ne
  apply pow_ne_zero 7 ne
  rw [sub_pow_char,r,curve_frobenius_nat,sub_self]

theorem CurveExpansion.multiplicity (E : CurveExpansion pu g c l)
    (ev : aeval (c+l) g = u) {m n : ℕ} (hn : n ≤ 3)
    (z : CurveO) (t : Fin n → CurveO) (inj : Function.Injective t)
    (diff : ∀ i, t i ≠ z) (mz : curveIn z ∈ ℚ⟮u⟯) (mt : ∀ i, curveIn (t i) ∈ ℚ⟮u⟯)
    (hz : aeval (c+l*curveIn z) g = u^m)
    (ht : ∀ i, aeval (c+l*curveIn (t i)) g = u^m)
    (nz : derivative (E.Q.map curveRed) ≠ 0) :
    n ≤ rootMultiplicity (m : CurveResidue) (derivative (E.Q.map curveRed)) := by
  have near (i) : curveUniform pu ∣ t i-z := by
    rw [curveO_dvd,curveUniform_val]
    apply curve_field_gap pu (by rw [map_sub]; exact sub_mem (mt i) mz)
    rw [←curveRed_zero,map_sub,E.residue ev (ht i),E.residue ev hz,sub_self]
  have dv := curve_fiber_variation pu hn z t inj diff near E.a E.Q
    (fun i => curveIn_inj ((E.fiber (ht i)).trans (E.fiber hz).symm))
  rw [E.residue ev hz] at dv
  let R := E.Q.map curveRed - C (curveRed (E.Q.eval z))
  have dr : derivative R = derivative (E.Q.map curveRed) := by
    unfold R; rw [derivative_sub,derivative_C,sub_zero]
  have ne : derivative R ≠ 0 := dr.symm ▸ nz
  have nr : R ≠ 0 := by intro h; exact ne (by rw [h,derivative_zero])
  have lb : n < rootMultiplicity (m:CurveResidue) R :=
    lt_of_not_ge (fun le => (rootMultiplicity_le_iff nr _ _).mp le dv)
  have ub := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero R
    (m:CurveResidue) ne
  rw [dr] at ub
  omega

variable {D : HigherData g h u} {i : Fin 6}

theorem HigherData.mixed_zero (M : DiskModel D.basePoly (D.c i) l)
    (size : ‖M.coeff‖ = ‖u-1‖) (ln : l ≠ 0) (lm : l ∈ ℚ⟮u⟯)
    (deg : (M.poly.map curveRed).natDegree = 7) (ev : aeval (D.c i+l) g = u)
    (full : D.group ‖l‖ i = Finset.univ) (E : CurveExpansion D.pu g (D.c i) l) :
    E.Q.map curveRed = 0 := by
  have sm := (natDegree_map_le (f := curveRed) (p := E.Q)).trans E.deg
  have der : derivative (E.Q.map curveRed) = 0 := by
    by_contra nz
    let R := derivative (E.Q.map curveRed)
    have six (a : Fin 6) : 1 ≤ rootMultiplicity ((a.val+1 : ℕ):CurveResidue) R := by
      obtain ⟨x,y,ne,mx,my,hx,hy⟩ := D.two_points M size ln lm deg a
      exact E.multiplicity ev (by decide : 1 ≤ 3) x (fun _ => y)
        (fun j k _ => Subsingleton.elim j k) (fun _ => ne.symm) mx (fun _ => my) hx
        (fun _ => hy) nz
    have lift (j) : ∃ z : CurveO, curveIn z ∈ ℚ⟮u⟯ ∧ D.c i+l*curveIn z = D.c j := by
      have near : ‖D.c j-D.c i‖ ≤ ‖l‖ := (Finset.mem_filter.mp
        (show j ∈ D.group ‖l‖ i by rw [full]; exact Finset.mem_univ _)).2
      have le : ‖(D.c j-D.c i)/l‖ ≤ 1 := by
        rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr ln),one_mul]; exact near
      refine ⟨curveInt _ le,div_mem (sub_mem (curve_centers_mem _ _ _) (curve_centers_mem _ _ _)) lm,?_⟩
      rw [curveInt_val,mul_div_cancel₀ _ ln,add_sub_cancel]
    choose z mz ez using lift
    have inj : Function.Injective z := fun j k e => D.inj (by rw [←ez j,←ez k,e])
    have hz (j) : aeval (D.c i+l*curveIn (z j)) g = u^0 := by rw [ez,(D.center j).1,pow_zero]
    let f (j : Fin 3) : Fin 6 := ⟨j.val+1,by omega⟩
    have zero := E.multiplicity ev (by decide : 3 ≤ 3) (z 0) (z ∘ f)
      (inj.comp (by unfold f; intro j k e; apply Fin.ext; simpa using congrArg Fin.val e))
      (fun j e => by have h : f j = 0 := inj e; unfold f at h; simp at h)
      (mz 0) (fun j => mz _) (hz 0) (fun j => hz _) nz
    have inj7 : Function.Injective (fun a : Fin 7 => (a.val : CurveResidue)) := by
      intro a b e
      have eq : (a.val:F) = b.val := (algebraMap F CurveResidue).injective (by simpa using e)
      exact (by decide : ∀ a b : Fin 7, (a.val:F) = b.val → a = b) a b eq
    have le := curve_root_sum _ inj7 R
    rw [Fin.sum_univ_succ] at le
    have lb : 6 ≤ ∑ a : Fin 6, rootMultiplicity (a.succ.val:CurveResidue) R :=
      le_trans (by simp) (Finset.sum_le_sum (s := Finset.univ) (fun a _ => six a))
    have ub : R.natDegree ≤ 8 := (natDegree_derivative_le ..).trans (by omega)
    change 3 ≤ rootMultiplicity ((0:Fin 7).val:CurveResidue) R at zero
    omega
  have at0 : (E.Q.map curveRed).eval 0 = 0 := by
    rw [←map_zero curveRed,eval_map,eval₂_at_apply,E.zero,map_zero]
  rw [curve_pure_of_derivative sm der at0,coeff_map,E.kill,map_zero,C_0,zero_mul]

end
end A066023.Parametric
