import A066023SevenGroups

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

local notation "J" => Option (Fin 6)
variable {g h : ℚ[X]} {u : L}
variable {D : SevenGrid g h u} (B : SevenCluster D)

theorem SevenCluster.finish (pu : IsPrimitiveRoot u 7) {W : L[X]} (dw : W.natDegree ≤ 20)
    {v : ℕ} (low : v ≤ 2)
    (out : ∀ a i, W.eval (D.t a (some i)) = curveIn (curveKappa pu i)*(u^a.val)^v)
    (count :
      let n := (enlargedRoots W.roots B.origin ‖B.scale‖ ‖u-1‖).card
      (B.sixSet = Finset.univ ∧ n ≤ 20) ∨
        (none ∉ B.group ∧ ((B.sixSet.card = 2 ∧ n ≤ 6) ∨ (B.sixSet.card = 3 ∧ n ≤ 9)))) :
    False := by
  let κ (i : J) := i.elim (0 : CurveO) (curveKappa pu)
  let T := B.group.erase none
  have dt : B.sixSet.card = T.card := by
    apply Finset.card_bij (fun i _ => some i)
    · exact fun i h => Finset.mem_erase.mpr ⟨by simp,B.six_mem.mp h⟩
    · exact fun _ _ _ _ eq => Option.some.inj eq
    · rintro (_|j) hj
      · exact ((Finset.mem_erase.mp hj).1 rfl).elim
      exact ⟨j,B.six_mem.mpr (Finset.mem_erase.mp hj).2,rfl⟩
  have outside (i) (hi : i ∈ T) (a) : W.eval (D.t a i) = curveIn (κ i)*(u^a.val)^v := by
    cases i with
    | none => exact ((Finset.mem_erase.mp hi).1 rfl).elim
    | some j => exact out a j
  let n := (enlargedRoots W.roots B.origin ‖B.scale‖ ‖u-1‖).card
  have small : n < T.card*7 := by
    rw [←dt]
    rcases count with ⟨all,le⟩ | ⟨_,cases⟩
    · rw [all,Finset.card_univ,Fintype.card_fin]; exact lt_of_le_of_lt le (by decide)
    · unfold n; omega
  obtain ⟨μ,V,z,inj,deg,grow,values,fact,ev⟩ := B.output_rep pu W v κ
    (Finset.erase_subset none B.group) outside small
  let P := B.product+C μ
  let f (i : Fin 6) := z (some i)
  have fi : Set.InjOn f B.sixSet := fun _ hi _ hj e =>
    Option.some.inj (inj (B.six_mem.mp hi) (B.six_mem.mp hj) e)
  have fine (i) (hi : i ∈ B.sixSet) :
      X^7-C (algebraMap F CurveModSeven (f i)) ∣ V.map curveMod -
        C (curveMod (curveKappa pu i))*(P.map curveMod)^v := by
    have mem := B.six_mem.mp hi
    have ht : some i ∈ T := Finset.mem_erase.mpr ⟨by simp,mem⟩
    exact curve_local_output curveMod (B.point_injective mem) (fact _ mem).2
      (fun a => congrFun (values _ ht) a)
  rcases count with ⟨all,_⟩|⟨far,pair⟩
  · have full (i) : i ∈ B.sixSet := all.symm ▸ Finset.mem_univ _
    apply B.full_impossible pu μ low (deg.trans dw)
      (B.orbit pu (fun i => B.six_mem.mp (full i)) z inj ev)
    exact fun i => fine i (full i)
  have coarse (i) (hi : i ∈ B.sixSet) :
      X^7-C (algebraMap F CurveResidue (f i)) ∣ V.map curveRed -
        C (curveRed (curveKappa pu i))*(P.map curveRed)^v := by
    have mem := B.six_mem.mp hi
    have ht : some i ∈ T := Finset.mem_erase.mpr ⟨by simp,mem⟩
    exact curve_local_output curveRed (B.point_injective mem) (fact _ mem).1
      (fun a => congrFun (values _ ht) a)
  have dp : (P.map curveRed).natDegree = B.sixSet.card :=
    (B.input_degrees μ).1.trans (B.card_six far)
  have pn : P.map curveRed ≠ 0 := by intro eq; rw [eq,natDegree_zero] at dp; omega
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < B.sixSet.card by omega)
  have lower := curve_pair_bound (pow_ne_zero v pn) (by
    rw [natDegree_pow,dp]
    exact lt_of_le_of_lt (Nat.mul_le_mul low (show B.sixSet.card ≤ 3 by omega)) (by decide))
    (curve_red_separate pu ne) (coarse i hi) (coarse j hj)
  rw [natDegree_pow,dp] at lower
  have dr := (curve_growth_degrees pu grow).1
  have three : B.sixSet.card = 3 := by omega
  rw [three] at lower
  have zero : v = 0 := by omega
  subst v
  apply seven_triple_zero pu (N := n) (T := B.sixSet) (by unfold n; omega) grow (by omega) fi
  simpa only [pow_zero] using fine

end
end A066023.Parametric
