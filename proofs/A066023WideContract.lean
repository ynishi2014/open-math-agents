import A066023WideScale
import A066023HigherEnlarge

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

theorem wide_mass_contract (s : Multiset L) {z : L} {t : ℝ}
    (uz : ‖z‖ ≤ 1) (st : t ≤ 1)
    (near : ∀ x ∈ s, ‖x‖ ≤ 1 → ‖x-z‖ ≤ t) :
    curveMass s z t = curveMass s 0 1 * t^(insideRoots s 0 1).card := by
  induction s using Multiset.induction_on with
  | empty => simp [curveMass,insideRoots]
  | @cons x s ih =>
    have prev := ih (fun y hy => near _ (Multiset.mem_cons_of_mem hy))
    have eq (c : L) (a : ℝ) : curveMass (x ::ₘ s) c a =
        max a ‖c-x‖ * curveMass s c a := by
      simp [curveMass]
    rw [eq,eq,prev,zero_sub,norm_neg,norm_sub_rev]
    by_cases le : ‖x‖ ≤ 1
    · rw [max_eq_left (near x (Multiset.mem_cons_self ..) le),max_eq_left le]
      simp only [insideRoots,Multiset.filter_cons,sub_zero,if_pos le,
        Multiset.singleton_add,Multiset.card_cons,pow_succ]
      ring
    · have gt := lt_of_not_ge le
      have sub : ‖x-z‖ = ‖x‖ := by
        rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact (uz.trans_lt gt).ne'),norm_neg,max_eq_left (uz.trans gt.le)]
      rw [sub,max_eq_right (st.trans gt.le),max_eq_right gt.le]
      simp only [insideRoots,Multiset.filter_cons,sub_zero,if_neg le,zero_add,mul_assoc]

theorem wide_disk_one (P : CurveO[X]) (nz : P.map curveRed ≠ 0)
    (N : DiskModel (P.map curveIn) 0 1) :
    ‖N.coeff‖ = 1 ∧ (insideRoots (P.map curveIn).roots 0 1).card = (P.map curveRed).natDegree ∧
    (curveOpen (P.map curveIn).roots 0 1).card = rootMultiplicity 0 (P.map curveRed) := by
  have eq : curveScale (P.map curveIn) 0 1 = C 1 * P.map curveIn := by simp [curveScale]
  have norm := (N.identify one_ne_zero nz eq).1
  obtain ⟨cl,op⟩ := N.counts one_ne_zero nz eq
  simpa using And.intro norm.symm (And.intro cl.symm (op 0).symm)

theorem wide_coeff_on_disk {P : L[X]} {z t : L} (M : DiskModel P z t) (j : ℕ) :
    ‖(taylor z P).coeff j‖ * ‖t‖^j ≤ ‖M.coeff‖ := by
  have e := congrArg (fun Q : L[X] => ‖Q.coeff j‖) M.scaled
  change ‖(curveScale P z t).coeff j‖ = _ at e
  rw [wide_scale_coeff,curveScale,map_one,one_mul,add_comm (C z),←taylor_apply,
    norm_mul,norm_pow] at e
  simp only [coeff_C_mul,coeff_map,norm_mul] at e
  exact e.le.trans (mul_le_of_le_one_right (norm_nonneg _) (curveIn_bound _))

theorem wide_disk_values {P : CurveO[X]} {z : CurveO} {t : L}
    (deg : (P.map curveRed).natDegree = 7)
    (nt : t ≠ 0) (st : ‖t‖ ≤ 1)
    (near : ∀ x : L, (P.map curveIn).eval x = 0 → ‖x‖ ≤ 1 → ‖x-curveIn z‖ ≤ ‖t‖) :
    ‖curveIn (P.eval z)‖ ≤ ‖t‖^7 ∧ ‖curveIn ((derivative P).eval z)‖ ≤ ‖t‖^6 := by
  have nz : P.map curveRed ≠ 0 := by intro e; rw [e,natDegree_zero] at deg; contradiction
  have pn : P ≠ 0 := fun e => nz (by rw [e,Polynomial.map_zero])
  have nn : P.map curveIn ≠ 0 :=
    fun e => pn (Polynomial.map_injective curveIn curveIn_inj (by rw [e,Polynomial.map_zero]))
  obtain ⟨N⟩ := disk_models nn 0 1 one_ne_zero
  obtain ⟨norm,card,_⟩ := wide_disk_one P nz N
  obtain ⟨M⟩ := disk_models nn (curveIn z) t nt
  have r := wide_mass_contract (P.map curveIn).roots (curveIn_bound z) st
    (fun x hx => near _ (mem_roots'.mp hx).2)
  have val : ‖M.coeff‖ = ‖t‖^7 := by
    rw [M.norm,r,card,deg,←mul_assoc]
    rw [N.norm,norm_one] at norm
    rw [norm,one_mul]
  have lo := wide_coeff_on_disk M 0
  have hi := wide_coeff_on_disk M 1
  rw [taylor_coeff_zero,eval_map,eval₂_at_apply,pow_zero,mul_one,val] at lo
  rw [taylor_coeff_one,derivative_map,eval_map,eval₂_at_apply,pow_one,val,
    pow_succ ‖t‖ 6] at hi
  exact ⟨lo,le_of_mul_le_mul_right hi (norm_pos_iff.mpr nt)⟩

end
end A066023.Parametric
