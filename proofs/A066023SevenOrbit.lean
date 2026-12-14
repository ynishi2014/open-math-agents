import A066023SevenRowUnit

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

theorem seven_orbit_of_generator (z : Fin 6 → F) (inj : Function.Injective z)
    (a b : F) (rec : ∀ i, z (exponentMul 2 i) = a*z i+b) : curveOrbit z := by
  have h0 : z 2 = a*z 0+b := rec 0
  have h2 : z 1 = a*z 2+b := rec 2
  have h1 : z 5 = a*z 1+b := rec 1
  have h5 : z 3 = a*z 5+b := rec 5
  have h3 : z 4 = a*z 3+b := rec 3
  have h4 : z 0 = a*z 4+b := rec 4
  have aa : a = 3 ∨ a = 5 := by
    have no : ∀ a : F, a = 3 ∨ a = 5 ∨ a = 0 ∨ a = 1 ∨ a^2+a+1 = 0 ∨ a+1 = 0 := by decide
    rcases no a with h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · subst a
      exact (inj.ne (by decide : (1:Fin 6) ≠ 2) (by linear_combination h2-h0)).elim
    · subst a
      have sh : (6:F) ≠ 0 := by decide
      have eq : b = 0 := by
        apply mul_left_cancel₀ sh
        linear_combination -h0-h2-h1-h5-h3-h4
      exact (inj.ne (by decide : (2:Fin 6) ≠ 0) (by rw [h0,eq];ring)).elim
    · apply (inj.ne (by decide : (5:Fin 6) ≠ 0) _).elim
      linear_combination h1+a*h2+a^2*h0+((a-1)*z 0+b)*h
    · apply (inj.ne (by decide : (1:Fin 6) ≠ 0) _).elim
      linear_combination h2+a*h0+((a-1)*z 0+b)*h
  have ne : 1-a ≠ 0 := by rcases aa with rfl|rfl <;> decide
  let m := b/(1-a)
  let n := z 0-m
  have mb : m*(1-a) = b := div_mul_cancel₀ _ ne
  have nz : n ≠ 0 := by
    intro eq
    have ez := sub_eq_zero.mp eq
    change z 0 = m at ez
    apply inj.ne (by decide : (2:Fin 6) ≠ 0)
    rw [h0,ez,←mb]; ring
  let f (i : Fin 6) := if a = 3 then diskIndex i else (diskIndex i)⁻¹
  have step (i) : f (exponentMul 2 i) = a * f i := by
    unfold f
    rw [diskIndex_mul]
    rcases aa with rfl|rfl
    · simp only [if_true]; rfl
    · have inv : (diskIndex 2)⁻¹ = 5 := (eq_inv_of_mul_eq_one_right (by decide :
        diskIndex 2 * (5:F) = 1)).symm
      rw [if_neg (by decide : (5:F) ≠ 3), if_neg (by decide : (5:F) ≠ 3),mul_inv,inv]
  have induction_step (i) (h : z i = m+n*f i) : z (exponentMul 2 i) = m+n*f (exponentMul 2 i) := by
    rw [rec,h,step,←mb]; ring
  have e0 : z 0 = m+n*f 0 := by
    have e : f 0 = 1 := by simp [f,diskIndex]
    rw [e]; unfold n; ring
  have e2 : z 2 = m+n*f 2 := induction_step 0 e0
  have e1 : z 1 = m+n*f 1 := induction_step 2 e2
  have e5 : z 5 = m+n*f 5 := induction_step 1 e1
  have e3 : z 3 = m+n*f 3 := induction_step 5 e5
  have e4 : z 4 = m+n*f 4 := induction_step 3 e3
  have e (i) : z i = m+n*f i := by fin_cases i <;> assumption
  refine ⟨m,n,nz,?_⟩
  by_cases yes : a = 3
  · exact Or.inl (fun i => by simpa only [f,if_pos yes] using e i)
  · right
    intro i
    rw [e,show f i = (diskIndex i)⁻¹ from if_neg yes,add_mul,mul_assoc,
      inv_mul_cancel₀ (diskIndex_ne i),mul_one]

theorem PrimeResidue.red {x : L} {a : F} (r : PrimeResidue x a) :
    curveRed (curveInt x r.le) = algebraMap F CurveResidue a := by
  obtain ⟨n,rfl,h⟩ := r
  rw [map_intCast,←map_intCast curveRed,←sub_eq_zero,←map_sub,curveRed_zero,map_sub,
    map_intCast,curveInt_val]
  exact h

theorem SevenCluster.orbit (pu : IsPrimitiveRoot u 7)
    (full : ∀ i, some i ∈ B.group) (z : J → F) (inj : Set.InjOn z B.group)
    (ev : ∀ i (hi : i ∈ B.group), curveRed (B.point hi 0) = algebraMap F CurveResidue (z i)) :
    curveOrbit (fun i => z (some i)) := by
  obtain ⟨σ,su,iso⟩ := curve_rotation_exists pu (curve_primitive_pow pu 2)
  obtain ⟨k,hk⟩ := curve_field_order pu B.field B.scale_ne
  let a := diskIndex 2 ^ k
  let c (i : Fin 6) := D.t 0 (some i)
  let p (i : Fin 6) := B.point (full i) 0
  let r := exponentMul 2
  have move (i) : σ (c i) = c (r i) := by
    unfold c r; rw [D.center,D.center,curve_centers_rotate pu D.A 2 σ su]
  have sub (i j) : curveIn (p i-p j) = (c i-c j)/B.scale := by
    rw [map_sub]; exact B.coord_sub _ _ _ _
  have diff (i j) : z (some (r i)) - z (some (r j)) = a*(z (some i)-z (some j)) := by
    by_cases h : i = j
    · simp [h]
    have d := B.point_sep (full i) (full j) (by simpa using h) 0
    change ‖curveIn (p i)-curveIn (p j)‖ = 1 at d
    rw [←map_sub,sub,norm_div,div_eq_iff B.scale_pos.ne',one_mul] at d
    have mem : c i-c j ∈ ℚ⟮u⟯ := sub_mem (D.center_mem _) (D.center_mem _)
    have rot := curve_rotate_order pu mem k (d.trans hk) 2 σ su iso
    let w := curveInt _ rot.le
    have eq : p (r i)-p (r j) = w * (p i-p j) := by
      apply curveIn_inj
      have ne : c i-c j ≠ 0 := norm_pos_iff.mp (d.symm ▸ B.scale_pos)
      rw [map_mul,sub,sub,←move,←move,←map_sub]
      unfold w
      rw [curveInt_val,←mul_div_assoc,div_mul_cancel₀ _ ne]
    have h := congrArg curveRed eq
    apply (algebraMap F CurveResidue).injective
    rw [map_sub,map_mul,show curveRed w = algebraMap F CurveResidue a from rot.red] at h
    simp only [map_sub,p,ev] at h
    simpa only [map_sub,map_mul,a] using h
  apply seven_orbit_of_generator _ (fun i j e => Option.some.inj (inj (full i) (full j) e))
    a (z (some (r 0))-a*z (some 0))
  intro i
  exact show z (some (r i)) = a*z (some i)+(z (some (r 0))-a*z (some 0)) by
    linear_combination diff i 0

end
end A066023.Parametric
