import A066023CurveDisks

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical

theorem curve_disjoint_inj {c t : Fin 6 → L} {R : ℝ}
    (sep : ∀ i j, i ≠ j → R < ‖c i - c j‖)
    (near : ∀ i, ‖t i - c i‖ ≤ R) : Function.Injective t := by
  intro i j eq
  by_contra ne
  have left := near i
  rw [norm_sub_rev,eq] at left
  exact (sep i j ne).not_ge ((curve_ultra _ (t j) _).trans (max_le left (near j)))

theorem curve_roots_six {K : Type*} [Field K] [IsAlgClosed K] {P : K[X]}
    (deg : P.natDegree = 6) {t : Fin 6 → K}
    (inj : Function.Injective t) (root : ∀ i, P.eval (t i) = 0) :
    P.roots = Finset.univ.val.map t := by
  have ne : P ≠ 0 := by intro e; rw [e,natDegree_zero] at deg; omega
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.prod_X_sub_C_dvd_iff_le_roots ne _).mp
    rw [Multiset.map_map]
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
      (fun i => dvd_iff_isRoot.mpr (root i))
  · rw [←(IsAlgClosed.splits P).natDegree_eq_card_roots,deg,Multiset.card_map]
    simp

/-- The 42 roots are simple and are indexed by the seven input values and
the six disjoint disks. The labels of the six centers fix the disk order. -/
theorem curve_six_grid {g h : ℚ[X]} (deg : g.natDegree = 6)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {u : L} (pu : IsPrimitiveRoot u 7) :
    ∃ (A : ℚ[X]) (R : ℝ) (t : Fin 7 → Fin 6 → L),
      0 < R ∧
      (∀ i j, i ≠ j → R < ‖curveCenters A u i - curveCenters A u j‖) ∧
      (∀ i, t 0 i = curveCenters A u i ∧ aeval (t 0 i) h = u^(i.val+1)) ∧
      (∀ a i, aeval (t a i) g = u^a.val ∧ (aeval (t a i) h)^7 = 1 ∧
        ‖t a i - curveCenters A u i‖ ≤ R) ∧
      Function.Injective (fun p : Fin 7 × Fin 6 => t p.1 p.2) ∧
      ∀ a, (g.map (algebraMap ℚ L) - C (u^a.val)).roots = Finset.univ.val.map (t a) := by
  obtain ⟨A,R,pos,atOne,disj,disks⟩ := curve_six_disks deg sm dv bad pu
  have roots (a : Fin 7) := disks (u^a.val) (by rw [←pow_mul,Nat.mul_comm,pow_mul,
    pu.pow_eq_one,one_pow])
  choose t ht using roots
  have inj (a : Fin 7) := curve_disjoint_inj disj (t := t a) (fun i => (ht a i).2.2)
  have all (a : Fin 7) : (g.map (algebraMap ℚ L) - C (u^a.val)).roots =
      Finset.univ.val.map (t a) := by
    apply curve_roots_six _ (inj a)
    · intro i; rw [eval_sub,eval_C,eval_map_algebraMap,(ht a i).1,sub_self]
    · rw [natDegree_sub_C,natDegree_map,deg]
  refine ⟨A,R,t,pos,disj,?_,ht,?_,all⟩
  · intro i
    have mem : curveCenters A u i ∈ (g.map (algebraMap ℚ L) - C (u^(0:Fin 7).val)).roots := by
      apply mem_roots'.mpr
      constructor
      · intro e
        have d := congrArg natDegree e
        rw [natDegree_sub_C,natDegree_map,natDegree_zero,deg] at d
        omega
      · rw [IsRoot,eval_sub,eval_map_algebraMap,(atOne i).1,eval_C]
        simp
    rw [all 0] at mem
    obtain ⟨j,_,eq⟩ := Multiset.mem_map.mp mem
    have ij : i = j := by
      by_contra ne
      exact (disj i j ne).not_ge (by rw [←eq]; exact (ht 0 j).2.2)
    subst j
    exact ⟨eq,eq.symm ▸ (atOne i).2⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ eq
    change t a i = t b j at eq
    have e := congrArg (fun x => aeval x g) eq
    rw [(ht a i).1,(ht b j).1] at e
    have ab : a = b := Fin.ext (pu.pow_inj a.isLt b.isLt e)
    subst b
    exact Prod.ext rfl (inj a eq)

end
end A066023.Parametric
