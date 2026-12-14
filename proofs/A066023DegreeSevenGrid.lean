import A066023DegreeSevenBoundaries

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

variable {u : L} {g h : ℚ[X]}

theorem curve_disk_witness (pos : 0 < g.natDegree)
    (dv : g^7-1 ∣ h^7-1) (pu : IsPrimitiveRoot u 7) {R : ℝ}
    {c : L} (gc : aeval c g = 1) (bd : ∃ t, ‖t-c‖ = R ∧ ‖u-1‖ ≤ ‖aeval t g - 1‖)
    (a : Fin 7) :
    ∃ y, aeval y g = u^a.val ∧ (aeval y h)^7 = 1 ∧ ‖y-c‖ ≤ R := by
  obtain ⟨b,hb,changeB⟩ := bd
  let v := u^a.val
  have hv : v^7 = 1 := by unfold v; rw [←pow_mul,Nat.mul_comm,pow_mul,pu.pow_eq_one,one_pow]
  let P := g.map (algebraMap ℚ L) - C v
  have ne : P ≠ 0 := by
    intro eq
    have d := congrArg natDegree eq
    unfold P at d
    rw [natDegree_sub_C,natDegree_map,natDegree_zero] at d
    omega
  have var : ‖P.eval c‖ ≤ ‖P.eval b - P.eval c‖ := by
    simp only [P,eval_sub,eval_map_algebraMap,eval_C,gc,sub_sub_sub_cancel_right]
    by_cases eq : v = 1
    · simp [eq]
    rw [norm_sub_rev]
    exact (curve_pi_eq (isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
      ((mem_nthRootsFinset (by decide) _).mpr hv) eq) pu).le.trans changeB
  obtain ⟨t,eq,near⟩ := curve_disk_root P b _ ne var
  rw [hb] at near
  have gt : aeval t g = v := sub_eq_zero.mp (by simpa only [P,eval_sub,eval_C,
    eval_map_algebraMap] using eq)
  refine ⟨t,gt,?_,near⟩
  obtain ⟨k,hk⟩ := dv
  have e := congrArg (aeval t) hk
  simp only [map_sub,map_pow,map_one,map_mul,gt,hv,sub_self,zero_mul] at e
  exact sub_eq_zero.mp e

theorem curve_full_roots {I : Type} [Fintype I] {K : Type*} [Field K] [IsAlgClosed K]
    {P : K[X]} (pos : 0 < P.natDegree) (deg : P.natDegree = Fintype.card I) {t : I → K}
    (inj : Function.Injective t) (root : ∀ i, P.eval (t i) = 0) :
    P.roots = Finset.univ.val.map t := by
  have ne : P ≠ 0 := by intro e; rw [e,natDegree_zero] at pos; omega
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.prod_X_sub_C_dvd_iff_le_roots ne _).mp
    rw [Multiset.map_map]
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj)
      (fun i => dvd_iff_isRoot.mpr (root i))
  · rw [←(IsAlgClosed.splits P).natDegree_eq_card_roots,deg,Multiset.card_map]
    simp

/-- The additional index none is the disk containing the rational root. -/
structure SevenGrid (g h : ℚ[X]) (u : L) where
  A : ℚ[X]
  r : ℚ
  R : ℝ
  t : Fin 7 → Option (Fin 6) → L
  pos : 0 < R
  radius : ∃ x ∈ ℚ⟮u⟯, ‖x‖ = R
  center : ∀ i, t 0 (some i) = curveCenters A u i
  rational : t 0 none = algebraMap ℚ L r
  sep : ∀ i j, i ≠ j → R < ‖t 0 i-t 0 j‖
  gt : ∀ a i, aeval (t a i) g = u^a.val
  ht : ∀ a i, (aeval (t a i) h)^7 = 1
  base : ∀ i, aeval (t 0 (some i)) h = u^(i.val+1)
  origin : aeval (t 0 none) h = 1
  near : ∀ a i, ‖t a i-t 0 i‖ ≤ R
  inj : Function.Injective (fun p : Fin 7 × Option (Fin 6) => t p.1 p.2)
  roots : ∀ a, (g.map (algebraMap ℚ L) - C (u^a.val)).roots = Finset.univ.val.map (t a)

theorem degree_seven_grid (deg : g.natDegree = 7)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    Nonempty (SevenGrid g h u) := by
  obtain ⟨A,r,R,pos,radius,atOne,atR,sep,far,bd,rb⟩ := degree_seven_boundaries deg sm dv bad pu
  let c (i : Option (Fin 6)) := i.elim (algebraMap ℚ L r) (curveCenters A u)
  have disj (i j) (ne : i ≠ j) : R < ‖c i-c j‖ := by
    cases i <;> cases j
    · contradiction
    · rw [norm_sub_rev]; exact far _
    · exact far _
    · exact sep _ _ (fun e => ne (congrArg some e))
  have gc (i) : aeval (c i) g = 1 := by cases i; exact atR.1; exact (atOne _).1
  have all (a : Fin 7) (i) :
      ∃ t, aeval t g = u^a.val ∧ (aeval t h)^7 = 1 ∧ ‖t-c i‖ ≤ R := by
    apply curve_disk_witness (by omega) dv pu (gc i)
    cases i with
    | none => exact rb
    | some i =>
      obtain ⟨y,d,e⟩ := bd i
      exact ⟨y,d,e.symm.le⟩
  choose t ht using all
  have inj (a : Fin 7) : Function.Injective (t a) := by
    intro i j eq
    by_contra ne
    have le := (ht a i).2.2
    rw [norm_sub_rev,eq] at le
    exact (disj i j ne).not_ge ((curve_ultra _ (t a j) _).trans (max_le le (ht a j).2.2))
  have roots (a : Fin 7) : (g.map (algebraMap ℚ L) - C (u^a.val)).roots =
      Finset.univ.val.map (t a) := by
    apply curve_full_roots _ _ (inj a)
    · intro i; rw [eval_sub,eval_C,eval_map_algebraMap,(ht a i).1,sub_self]
    · rw [natDegree_sub_C,natDegree_map,deg]; decide
    · rw [natDegree_sub_C,natDegree_map,deg]; simp
  have zero (i) : t 0 i = c i := by
    have mem : c i ∈ (g.map (algebraMap ℚ L) - C (u^(0:Fin 7).val)).roots := by
      apply mem_roots'.mpr
      constructor
      · intro e
        have d := congrArg natDegree e
        rw [natDegree_sub_C,natDegree_map,natDegree_zero,deg] at d
        omega
      · rw [IsRoot,eval_sub,eval_map_algebraMap,gc,eval_C]; simp
    rw [roots] at mem
    obtain ⟨j,_,eq⟩ := Multiset.mem_map.mp mem
    have ij : i = j := by
      by_contra ne
      exact (disj i j ne).not_ge (by rw [←eq]; exact (ht 0 j).2.2)
    exact ij.symm ▸ eq
  refine ⟨⟨A,r,R,t,pos,radius,fun i => zero (some i),zero none,?_,fun a i => (ht a i).1,
    fun a i => (ht a i).2.1,?_,?_,?_,?_,roots⟩⟩
  · intro i j ne; rw [zero,zero]; exact disj i j ne
  · intro i; rw [zero]; exact (atOne i).2
  · rw [zero]; exact atR.2
  · intro a i; rw [zero]; exact (ht a i).2.2
  · rintro ⟨a,i⟩ ⟨b,j⟩ eq
    change t a i = t b j at eq
    have e := congrArg (fun x => aeval x g) eq
    rw [(ht a i).1,(ht b j).1] at e
    have ab : a = b := Fin.ext (pu.pow_inj a.isLt b.isLt e)
    subst b
    exact Prod.ext rfl (inj a eq)

end
end A066023.Parametric
