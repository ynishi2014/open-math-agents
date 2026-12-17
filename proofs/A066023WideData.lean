import A066023CurveGap

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7

/-- The common data in degrees ten and eleven. Unlike the degree-nine
argument, no condition relates the number of marked points in a primitive
fiber to the degree of the residual factor. -/
structure WideData (g h : ℚ[X]) (u : L) where
  pu : IsPrimitiveRoot u 7
  lo : 10 ≤ g.natDegree
  hi : g.natDegree ≤ 11
  dh : h.natDegree < 3*g.natDegree
  dv : g^7-1 ∣ h^7-1
  D : ℚ[X]
  J : ℚ[X]
  A : ℚ[X]
  degree : J.natDegree + 6 = g.natDegree
  nz : J ≠ 0
  div : J ∣ h-1
  fac : g-1 = D*J
  centers : ∀ x : L, IsPrimitiveRoot x 7 →
    aeval (aeval x A) D = 0 ∧ aeval (aeval x A) h = x ∧
    D.map (algebraMap ℚ L) = ∏ i : Fin 6, (X-C (curveCenters A x i))
  high : ∀ x : L, IsPrimitiveRoot x 7 →
    ∃ b : Fin 4 → L, Function.Injective b ∧ ∀ j,
      b j ∈ ℚ⟮x⟯ ∧ aeval (b j) g = x ∧ aeval (b j) h = x^(j.val+3)

variable {g h : ℚ[X]} {u : L}

theorem curve_wide_data (lo : 10 ≤ g.natDegree) (hi : g.natDegree ≤ 11)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    Nonempty (WideData g h u) := by
  obtain ⟨D,J,A,_,_,_,fac,nz,deg,d,sec⟩ :=
    curve_residual_factor (by omega) (by omega) sm dv bad
  exact ⟨⟨pu,lo,hi,(curve_singletons (by omega) (by omega) sm dv bad).1,dv,D,J,A,deg,nz,d,
    fac,sec,fun _ p => curve_four_primitive_points (by omega) (by omega) sm dv bad p⟩⟩

variable (D : WideData g h u)

abbrev WideData.c := curveCenters D.A u
abbrev WideData.extra := (D.J.map (algebraMap ℚ L)).roots

theorem WideData.center (i : Fin 6) :
    aeval (D.c i) g = 1 ∧ aeval (D.c i) h = u^(i.val+1) := by
  have e := D.centers _ (curve_primitive_pow D.pu i)
  refine ⟨sub_eq_zero.mp ?_,e.2.1⟩
  have d : aeval (D.c i) D.D = 0 := e.1
  have f := congrArg (aeval (D.c i)) D.fac
  rwa [map_sub,map_one,map_mul,d,zero_mul] at f

theorem WideData.inj : Function.Injective D.c := by
  intro i j e
  have same := congrArg (fun x => aeval x h) e
  rw [(D.center i).2,(D.center j).2] at same
  have ij := D.pu.pow_inj (by omega : i.val+1 < 7) (by omega : j.val+1 < 7) same
  exact Fin.ext (by omega)

theorem WideData.extra_card : D.extra.card = g.natDegree-6 := by
  unfold WideData.extra
  rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
  have := D.degree
  omega

theorem WideData.roots :
    (g.map (algebraMap ℚ L)-1).roots = Finset.univ.val.map D.c + D.extra := by
  have nz : (g-1).map (algebraMap ℚ L) ≠ 0 := by
    intro e
    have d := congrArg natDegree e
    rw [natDegree_map,←C_1,natDegree_sub_C,natDegree_zero] at d
    have := D.lo
    omega
  rw [D.fac,Polynomial.map_mul] at nz
  rw [←Polynomial.map_one (algebraMap ℚ L),←Polynomial.map_sub,D.fac,
    Polynomial.map_mul,roots_mul nz]
  congr 1
  apply curve_roots_six _ D.inj
  · intro i; rw [eval_map_algebraMap]; exact (D.centers _ (curve_primitive_pow D.pu i)).1
  · rw [(D.centers u D.pu).2.2,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp

theorem WideData.extra_div (v : ℕ) :
    D.J ∣ h-g^v := by
  have e : D.J ∣ g-1 := ⟨D.D,by rw [mul_comm]; exact D.fac⟩
  have ev : D.J ∣ g^v-1 := by
    simpa using e.trans (sub_dvd_pow_sub_pow g 1 v)
  simpa using dvd_sub D.div ev

theorem WideData.avoid (i : Fin 6) : D.c i ∉ D.extra := by
  intro mem
  have root := (mem_roots'.mp mem).2
  rw [IsRoot,eval_map_algebraMap] at root
  obtain ⟨Q,hQ⟩ := D.div
  have e := congrArg (aeval (D.c i)) hQ
  rw [map_sub,map_one,map_mul,root,zero_mul,(D.center i).2] at e
  exact (curve_primitive_pow D.pu i).ne_one (by decide) (sub_eq_zero.mp e)

abbrev WideData.basePoly (_D : WideData g h u) := g.map (algebraMap ℚ L)-1

theorem WideData.base_ne : D.basePoly ≠ 0 := by
  intro z
  have d := congrArg natDegree z
  unfold basePoly at d
  rw [←C_1,natDegree_sub_C,natDegree_map,natDegree_zero] at d
  have := D.lo
  omega

theorem WideData.shift_ne (t : L) : D.basePoly-C t ≠ 0 := by
  intro z
  have d := congrArg natDegree z
  unfold basePoly at d
  rw [natDegree_sub_C,←C_1,natDegree_sub_C,natDegree_map,natDegree_zero] at d
  have := D.lo
  omega

abbrev WideData.allPoly (_D : WideData g h u) :=
  (g.map (algebraMap ℚ L))^7-1

theorem WideData.all_degree : D.allPoly.natDegree = 7*g.natDegree := by
  unfold allPoly
  rw [←C_1,natDegree_sub_C,natDegree_pow,natDegree_map]

theorem WideData.all_ne : D.allPoly ≠ 0 := by
  intro e
  have d := D.all_degree
  rw [e,natDegree_zero] at d
  have := D.lo
  omega

def WideData.group (r : ℝ) (i : Fin 6) :=
  Finset.univ.filter (fun j => ‖D.c j-D.c i‖ ≤ r)

theorem WideData.group_le (r : ℝ) (i j : Fin 6) :
    (D.group r i).card ≤ (D.group r j).card := by
  obtain ⟨k,hk⟩ := exponent_transitive i j
  apply Finset.card_le_card_of_injOn (exponentMul k)
  · intro a ha
    apply Finset.mem_filter.mpr
    rw [←hk,WideData.c,curve_isometry D.pu]
    exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ => exponent_injective k _ _

theorem WideData.mass_bound (r : ℝ) (i : Fin 6) (s : Multiset L)
    (inv : ∀ σ : L ≃ₐ[ℚ] L, s.map σ = s) :
    6*(insideRoots s (D.c i) r).card ≤ s.card*(D.group r i).card := by
  have sum (t : Multiset L) :
      ∑ j, (insideRoots t (D.c j) r).card ≤ t.card*(D.group r i).card := by
    induction t using Multiset.induction_on with
    | empty => simp [insideRoots]
    | @cons x t ih =>
      let T := Finset.univ.filter (fun j => ‖x-D.c j‖ ≤ r)
      have bound : T.card ≤ (D.group r i).card := by
        rcases T.eq_empty_or_nonempty with e|⟨j,hj⟩
        · simp [e]
        apply le_trans _ (D.group_le r j i)
        apply Finset.card_le_card
        intro k hk
        have a := (Finset.mem_filter.mp hk).2
        rw [norm_sub_rev] at a
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(curve_ultra _ x _).trans
          (max_le a (Finset.mem_filter.mp hj).2)⟩
      have step (j : Fin 6) : (insideRoots (x ::ₘ t) (D.c j) r).card =
          (insideRoots t (D.c j) r).card + if j ∈ T then 1 else 0 := by
        by_cases h : ‖x-D.c j‖ ≤ r <;> simp [T,insideRoots,h]
      simp only [step,Finset.sum_add_distrib,Multiset.card_cons,add_mul,one_mul]
      apply Nat.add_le_add ih
      simpa [←Finset.sum_filter] using bound
  have same (j) : (insideRoots s (D.c j) r).card = (insideRoots s (D.c i) r).card := by
    obtain ⟨k,rfl⟩ := exponent_transitive j i
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
    unfold insideRoots WideData.c
    conv_rhs => rw [←inv σ,←curve_centers_rotate D.pu D.A k σ su,Multiset.filter_map,
      Multiset.card_map]
    simp only [Function.comp_def,←map_sub,iso]
  have le := sum s
  simpa only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using le

theorem WideData.group_count {l : L} {i : Fin 6} (M : DiskModel D.basePoly (D.c i) l) :
    (M.poly.map curveRed).natDegree = (D.group ‖l‖ i).card +
      (insideRoots D.extra (D.c i) ‖l‖).card := by
  rw [M.closed,D.roots]
  unfold insideRoots
  rw [Multiset.filter_add,Multiset.card_add,Multiset.filter_map,Multiset.card_map]
  rfl

theorem WideData.group_pos (r : ℝ) (pos : 0 ≤ r) (i : Fin 6) :
    0 < (D.group r i).card := Finset.card_pos.mpr ⟨i,by simp [WideData.group,pos]⟩

theorem WideData.group_full (r : ℝ) (i : Fin 6) (size : 3 < (D.group r i).card) :
    D.group r i = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro k
  by_contra hk
  have sep : Disjoint (D.group r i) (D.group r k) := by
    apply Finset.disjoint_left.mpr
    intro j hi hj
    have b := (Finset.mem_filter.mp hj).2
    rw [norm_sub_rev] at b
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (curve_ultra _ (D.c j) _).trans (max_le b (Finset.mem_filter.mp hi).2)⟩)
  have le := Finset.card_le_univ (D.group r i ∪ D.group r k)
  rw [Finset.card_union_of_disjoint sep,Fintype.card_fin] at le
  have := D.group_le r i k
  omega

theorem WideData.open_bound (i : Fin 6) (r : ℝ)
    (sep : ∀ j, j ≠ i → r ≤ ‖D.c j-D.c i‖) (P : ℚ[X]) :
    6*(curveOpen (P.map (algebraMap ℚ L)).roots (D.c i) r).card ≤ P.natDegree := by
  let s := (P.map (algebraMap ℚ L)).roots
  have all (a b : Fin 6) (ne : a ≠ b) : r ≤ ‖D.c a-D.c b‖ := by
    obtain ⟨k,rfl⟩ := exponent_transitive b i
    rw [WideData.c,←curve_isometry D.pu D.A k a b]
    exact sep _ (fun e => ne (exponent_injective k _ _ e))
  have same (j) : (curveOpen s (D.c j) r).card = (curveOpen s (D.c i) r).card := by
    obtain ⟨k,rfl⟩ := exponent_transitive j i
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu k)
    unfold curveOpen WideData.c s
    conv_rhs => rw [←curve_rational_roots_map P σ,←curve_centers_rotate D.pu D.A k σ su,
      Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,←map_sub,iso]
  have le := (curve_open_sum (r := fun _ => r) (c := D.c) all s).trans (card_roots' _)
  simpa only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,natDegree_map]
    using le

theorem WideData.extra_far (i : Fin 6) (r : ℝ)
    (sep : ∀ j, j ≠ i → r ≤ ‖D.c j-D.c i‖) :
    ∀ t ∈ D.extra, r ≤ ‖D.c i-t‖ := by
  have le := D.open_bound i r sep D.J
  have zero : (curveOpen D.extra (D.c i) r).card = 0 := by
    have := D.hi
    have := D.degree
    unfold extra
    omega
  intro t ht
  rw [norm_sub_rev]
  by_contra! lt
  have m : t ∈ curveOpen D.extra (D.c i) r := Multiset.mem_filter.mpr ⟨ht,lt⟩
  rw [Multiset.card_eq_zero.mp zero] at m
  exact Multiset.notMem_zero _ m


end
end A066023.Parametric
