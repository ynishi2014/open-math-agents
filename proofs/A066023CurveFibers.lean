import A066023PolynomialSmall
import A066023PolynomialCubic

namespace A066023.Parametric
open Polynomial
noncomputable section
open scoped Classical

/-- The multiset of outputs retains the multiplicity of every input root. -/
def outputs (g h : ℚ[X]) (w : ℂ) := (fiber g w).map fun t => aeval t h

private theorem list_of_outputs {g h : ℚ[X]} {w z : ℂ} (hw : w^7 = 1)
    (pr : IsPrimitiveRoot z 7) (dv : g^7-1 ∣ h^7-1) :
    ∃ s : List ℕ, s.length = g.natDegree ∧ (∀ i ∈ s, i < 7) ∧
      fiberSum g h w = aeval z (moments 1 s) ∧
      ∀ i < 7, (outputs g h w).count (z^i) = s.count i := by
  let L := (outputs g h w).toList
  have get (y : ℂ) (hy : y ∈ L) : ∃ j : ℕ, j < 7 ∧ z^j = y := by
    have mem : y ∈ outputs g h w := by simpa [L] using hy
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp mem
    obtain ⟨k,hk⟩ := dv
    have eq := congrArg (aeval t) hk
    simp only [map_sub,map_pow,map_one,map_mul,of_fiber ht,hw,sub_self,zero_mul] at eq
    exact pr.eq_pow_of_pow_eq_one (sub_eq_zero.mp eq)
  let f (y : ℂ) := if p : y ∈ L then (get y p).choose else 0
  have spec (y : ℂ) (hy : y ∈ L) : f y < 7 ∧ z^(f y) = y := by
    simpa [f,hy] using (get y hy).choose_spec
  refine ⟨L.map f,by simp [L,outputs,fiber_card],?_,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    exact (spec y hy).1
  · rw [moment_eval, List.map_map]
    have eq : L.map ((fun i => z^(1*i)) ∘ f) = L := by
      refine (List.map_congr_left (g := id) (l := L) ?_).trans (List.map_id L)
      intro y hy
      simpa using (spec y hy).2
    rw [eq]
    change (outputs g h w).sum = _
    simp [L]
  · intro i hi
    have counts (l : List ℂ) (sub : ∀ y ∈ l, y ∈ L) :
        l.count (z^i) = (l.map f).count i := by
      induction l with
      | nil => rfl
      | cons y ys ih =>
        have ey := spec y (sub y (by simp))
        have iff : y = z^i ↔ f y = i :=
          ⟨fun e => pr.pow_inj ey.1 hi (ey.2.trans e),fun e => by rw [←e,ey.2]⟩
        have tailCount := ih (fun t ht => sub t (by simp [ht]))
        by_cases e : y = z^i
        · have eq := iff.mp e
          rw [e] at eq
          simp [tailCount,e,eq]
        · simp [tailCount,e,iff.not.mp e]
    rw [←counts L (fun _ => id),←Multiset.coe_count]
    simp [L]

private theorem count_from_trace {g h P : ℚ[X]} {w z : ℂ} (hw : w^7 = 1)
    (pr : IsPrimitiveRoot z 7) (dv : g^7-1 ∣ h^7-1)
    (trace : fiberSum g h w = aeval z P) (deg : P.natDegree ≤ 6) (i : ℕ) (hi : i < 7) :
    ((outputs g h w).count (z^i) : ℚ) = P.coeff i + (g.natDegree - P.eval 1) / 7 := by
  obtain ⟨s,len,low,first,counts⟩ := list_of_outputs hw pr dv
  let δ : ℚ := (g.natDegree-P.eval 1)/7
  let B := sevenSum (X:ℚ[X])
  have db : B.natDegree = 6 := by unfold B sevenSum; compute_degree!
  have bz : aeval z B = 0 := by
    have e := geometric z
    rw [pr.pow_eq_one,sub_self,mul_eq_zero] at e
    simpa [B,sevenSum] using e.resolve_left (sub_ne_zero.mpr (pr.ne_one (by decide)))
  have b1 : B.eval 1 = 7 := by norm_num [B,sevenSum]
  have bi : B.coeff i = 1 := by
    interval_cases i <;> norm_num [B,sevenSum,coeff_X_pow,coeff_X,coeff_one]
  have id : P+C δ*B = moments 1 s := by
    apply primitive_interpolate pr
      ((natDegree_add_le ..).trans (max_le deg ((natDegree_C_mul_le ..).trans db.le)))
      (moment_degree (fun j hj => by have := low j hj; omega))
    · rw [eval_add,eval_mul,eval_C,b1,moment_one,len]
      dsimp [δ]; ring
    · rw [map_add,map_mul,bz,mul_zero,add_zero,←trace,first]
  have e := congrArg (fun p : ℚ[X] => p.coeff (1*i)) id
  rw [moment_coeff (by decide),one_mul,coeff_add,coeff_C_mul,bi,mul_one] at e
  rw [counts i hi]
  exact e.symm

theorem curve_fiber_mem {g : ℚ[X]} (pos : 0 < g.natDegree) {t w : ℂ}
    (e : aeval t g = w) : t ∈ fiber g w := by
  apply mem_roots'.mpr
  refine ⟨?_,?_⟩
  · intro eq
    have de := congrArg natDegree eq
    rw [natDegree_sub_C,natDegree_map,natDegree_zero] at de
    omega
  · subst w
    simp [IsRoot,eval_map,aeval_def]

/-- The nonstandard branch must have a nontrivial output above 1. -/
theorem curve_primitive_output {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) :
    ∃ t : ℂ, aeval t g = 1 ∧ IsPrimitiveRoot (aeval t h) 7 := by
  by_contra none
  apply bad
  apply classify_unity_lift pos sm dv
  have dg : g-1 ∣ g^7-1 := ⟨sevenSum g,(geometric g).symm⟩
  have d : g-1 ∣ (h-1)*sevenSum h := by rw [geometric]; exact dg.trans dv
  apply IsCoprime.dvd_of_dvd_mul_right _ d
  apply coprime_of_disjoint_complex_roots
  intro t zero e
  have gu : aeval t g = 1 := sub_eq_zero.mp (by simpa using zero)
  have vanish : sevenSum (aeval t h) = 0 := by simpa [sevenSum] using e
  have eq := geometric (aeval t h)
  rw [vanish,mul_zero] at eq
  refine none ⟨t,gu,primitive_seven (sub_eq_zero.mp eq.symm) ?_⟩
  intro hu
  rw [hu] at vanish
  norm_num [sevenSum] at vanish

/-- Multiplicities for all inputs of degree below twelve. At 1 every
nontrivial output occurs once. Above a primitive input all four high
labels occur once, including multiplicities of the input roots. -/
theorem curve_singletons {g h : ℚ[X]} (pos : 0 < g.natDegree)
    (small : g.natDegree < 12) (sm : h.natDegree ≤ 3*g.natDegree)
    (dv : g^7-1 ∣ h^7-1) (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) :
    h.natDegree < 3*g.natDegree ∧
    (outputs g h 1).count 1 + 6 = g.natDegree ∧
    ∀ z : ℂ, IsPrimitiveRoot z 7 →
      (outputs g h 1).count z = 1 ∧
      ∀ i : ℕ, 3 ≤ i → i < 7 → (outputs g h z).count (z^i) = 1 := by
  have strict := lt_of_le_of_ne sm (fun eq =>
    bad (Or.inr (Or.inr (Or.inr (unity_of_cubic_degree pos eq dv)))))
  obtain ⟨P,dp,tp⟩ := trace_exists (k := 2) pos (h := h) strict
  have trace (z : ℂ) : fiberSum g h 1 = aeval z (C (P.eval 1)) := by
    rw [tp,eval_at_one,aeval_C]; rfl
  have c (z : ℂ) (pr : IsPrimitiveRoot z 7) :
      ((outputs g h 1).count z : ℚ) = (g.natDegree - P.eval 1) / 7 := by
    simpa using count_from_trace (w := 1) (by norm_num) pr dv (trace z) (by simp) 1 (by decide)
  obtain ⟨t,gt,pt⟩ := curve_primitive_output pos sm dv bad
  have ct := c _ pt
  have cm : 0 < (outputs g h 1).count (aeval t h) := Multiset.count_pos.mpr
    (Multiset.mem_map.mpr ⟨t,curve_fiber_mem pos gt,rfl⟩)
  have c0 := count_from_trace (w := 1) (by norm_num) pt dv (trace _) (by simp) 0 (by decide)
  rw [pow_zero,coeff_C_zero,eval_C] at c0
  have total : (outputs g h 1).count 1 + 6 * (outputs g h 1).count (aeval t h) =
      g.natDegree := by
    have e : ((outputs g h 1).count 1 : ℚ) + 6 * (outputs g h 1).count (aeval t h) =
        g.natDegree := by linarith only [c0,ct]
    exact_mod_cast e
  have one : (outputs g h 1).count (aeval t h) = 1 := by omega
  rw [one,Nat.cast_one] at ct
  refine ⟨strict,by omega,?_⟩
  intro z pr
  constructor
  · exact_mod_cast (c z pr).trans ct.symm
  · intro i lo hi
    have e := count_from_trace pr.pow_eq_one pr dv (tp z) (by omega) i hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),zero_add,←ct] at e
    exact_mod_cast e

end
end A066023.Parametric
