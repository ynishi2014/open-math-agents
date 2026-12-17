import A066023WideCases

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

theorem WideCluster.rational (P : ℚ[X]) (nz : P ≠ 0) :
    ∃ N : DiskModel (P.map (algebraMap ℚ L)) B.origin B.scale, N.coeff ∈ ℚ⟮u⟯ := by
  have ne := (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr nz
  obtain ⟨M⟩ := disk_models ne B.origin B.scale B.scale_ne
  let j := (M.poly.map curveRed).natDegree
  have nk : (M.poly.map curveRed).coeff j ≠ 0 := leadingCoeff_ne_zero.mpr M.nz
  rw [coeff_map,Ne,curveRed_zero] at nk
  have eq := congrArg (fun Q : L[X] => ‖Q.coeff j‖) M.scaled
  simp only [coeff_C_mul,coeff_map,norm_mul,le_antisymm (curveIn_bound _) (le_of_not_gt nk),mul_one] at eq
  obtain ⟨N,e⟩ := wide_move M ne B.scale_ne (r := B.scale) rfl (z := B.origin) (by simp) eq.symm
  have m := curve_scale_mem (P+1) B.origin_mem B.field j
  rw [Polynomial.map_add,Polynomial.map_one,add_sub_cancel_right] at m
  exact ⟨N,by rwa [e]⟩

theorem wide_scale_le {V T : CurveO[X]} {y : L} (nz : T.map curveRed ≠ 0)
    (eq : V.map curveIn = C y * T.map curveIn) : ‖y‖ ≤ 1 := by
  let j := (T.map curveRed).natDegree
  have nk : (T.map curveRed).coeff j ≠ 0 := leadingCoeff_ne_zero.mpr nz
  rw [coeff_map,Ne,curveRed_zero] at nk
  have e := congrArg (fun Q : L[X] => ‖Q.coeff j‖) eq
  simp only [coeff_C_mul,coeff_map,norm_mul,le_antisymm (curveIn_bound _) (le_of_not_gt nk),mul_one] at e
  exact e.ge.trans (curveIn_bound _)

theorem WideCluster.split_rep {W : ℚ[X]} {m : L} {V : CurveO[X]} (rep : B.Rep W m V)
    (mem : m ∈ ℚ⟮u⟯) (dvd : D.J ∣ W) (nz : W ≠ 0) :
    ∃ (A Q : CurveO[X]) (R : ℚ[X]) (y : L), V = A*Q ∧
      A.natDegree ≤ 5 ∧ A.map curveRed ≠ 0 ∧ (A.map curveRed).natDegree = B.k ∧
      (∀ i, curveIn (A.coeff i) ∈ ℚ⟮u⟯) ∧ R.natDegree = W.natDegree-D.J.natDegree ∧
      B.Rep R y Q ∧ y ∈ ℚ⟮u⟯ := by
  obtain ⟨R,wr⟩ := dvd
  rw [wr] at nz
  have rn := right_ne_zero_of_mul nz
  obtain ⟨N,nm⟩ := B.rational D.J D.nz
  obtain ⟨M⟩ := disk_models ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr rn)
    B.origin B.scale B.scale_ne
  let y := m*N.coeff
  have eq : V.map curveIn = C (y*M.coeff)*(N.poly*M.poly).map curveIn := by
    rw [B.link rep,wr,Polynomial.map_mul,curveScale,mul_comp,←curveScale,←curveScale,N.scaled,M.scaled,
      Polynomial.map_mul]
    unfold y; rw [map_mul,map_mul]; ring
  have np : (N.poly*M.poly).map curveRed ≠ 0 := by
    rw [Polynomial.map_mul]; exact mul_ne_zero N.nz M.nz
  let a := curveInt _ (wide_scale_le np eq)
  have repN : B.Rep D.J N.coeff⁻¹ N.poly := by
    intro x; rw [←eval_map_algebraMap,N.eval,inv_mul_cancel_left₀ N.nonzero]
  refine ⟨N.poly,C a*M.poly,R,y,?_,(B.deg repN).trans ?_,N.nz,?_,
    B.coeff_mem repN (inv_mem nm),?_,?_,mul_mem mem nm⟩
  · apply Polynomial.map_injective curveIn curveIn_inj
    rw [eq,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,curveInt_val]
    ring
  · have := D.hi; have := D.degree; omega
  · rw [N.closed,B.inside _ le_rfl]
  · rw [wr,natDegree_mul D.nz rn,Nat.add_sub_cancel_left]
  · intro x
    rw [eval_mul,eval_C,map_mul,curveInt_val,←eval_map_algebraMap,M.eval,mul_assoc]


end
end A066023.Parametric
