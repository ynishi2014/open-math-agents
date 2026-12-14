import A066023CurveQuadratic
import A066023CurveGalois
import A066023CurveHigh

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

local notation "F" => ZMod 7

def diskIndex (i : Fin 6) : F := i.val+1

theorem diskIndex_ne : ∀ i, diskIndex i ≠ 0 := by decide

theorem diskIndex_surj : ∀ x : F, x ≠ 0 → ∃ i, diskIndex i = x := by decide

theorem diskIndex_mul : ∀ r i, diskIndex (exponentMul r i) = diskIndex r * diskIndex i := by
  decide

theorem rotateInput_cast : ∀ r a, ((rotateInput r a).val : F) = diskIndex r * a.val := by
  decide

theorem rotateInput_surj : ∀ r a, ∃ b, rotateInput r b = a := by decide

private theorem finCast_inj : ∀ a b : Fin 7, (a.val : F) = b.val → a = b := by decide

theorem curve_label_rotation {u : L} (pu : IsPrimitiveRoot u 7)
    {h : ℚ[X]} {t : Fin 7 → Fin 6 → L} {b : Fin 7 → Fin 6 → Fin 7}
    (lab : ∀ a i, aeval (t a i) h = u^(b a i).val)
    (rot : ∀ r : Fin 6, ∃ σ : L ≃ₐ[ℚ] L, σ u = u^(r.val+1) ∧ (∀ x : L, ‖σ x‖ = ‖x‖) ∧
      ∀ a i, σ (t a i) = t (rotateInput r a) (exponentMul r i)) (r a i) :
    ((b (rotateInput r a) (exponentMul r i)).val : F) = diskIndex r * (b a i).val := by
  obtain ⟨σ,su,_,move⟩ := rot r
  have e := congrArg σ (lab a i)
  rw [←aeval_algHom_apply,move,lab,map_pow,su,←curve_rotate_input pu] at e
  rw [←rotateInput_cast r (b a i)]
  exact congrArg Nat.cast (pu.pow_inj (Fin.isLt _) (Fin.isLt _) e)

private theorem quad_spread {b : Fin 7 → Fin 6 → Fin 7}
    (rot : ∀ r a i, ((b (rotateInput r a) (exponentMul r i)).val : F) =
      diskIndex r * (b a i).val)
    {s : Fin 6} {v q : F}
    (base : ∀ a : Fin 7, ((b a s).val : F) = diskIndex s + v*a.val + q*(a.val:F)^2)
    (a : Fin 7) (i : Fin 6) :
    ((b a i).val : F) = diskIndex i + v*a.val + q*diskIndex s*(a.val:F)^2/diskIndex i := by
  obtain ⟨r,rfl⟩ := exponent_transitive s i
  obtain ⟨l,rfl⟩ := rotateInput_surj r a
  rw [rot,base,rotateInput_cast,diskIndex_mul]
  have := diskIndex_ne r
  have := diskIndex_ne s
  field_simp

private theorem fixed_high {b : Fin 6 → Fin 7} {v w : F} (nw : w ≠ 0)
    (shape : ∀ i, ((b i).val : F) = diskIndex i + v + w/diskIndex i)
    (unique : ∀ j : ℕ, 3 ≤ j → j < 7 → ∃! i, (b i).val = j)
    (j : ℕ) (lo : 3 ≤ j) (hi : j < 7) : (j-v)^2 = 4*w := by
  obtain ⟨i,hit,only⟩ := unique j lo hi
  have ni := diskIndex_ne i
  obtain ⟨k,hk⟩ := diskIndex_surj _ (div_ne_zero nw ni)
  have pair : ((b k).val : F) = (b i).val := by
    rw [shape,shape,hk]
    field_simp
    ring
  have eq := finCast_inj _ _ pair
  have ki := only k ((congrArg Fin.val eq).trans hit)
  subst k
  have wi := (eq_div_iff ni).mp hk
  have sj := shape i
  rw [hit,←hk] at sj
  rw [sj,←wi]
  ring

/-- Four singletons eliminate the quadratic term. In fact three suffice
to rule out a nonzero term by second differences. -/
theorem curve_affine_labels {b : Fin 7 → Fin 6 → Fin 7}
    (rot : ∀ r a i, ((b (rotateInput r a) (exponentMul r i)).val : F) =
      diskIndex r * (b a i).val)
    (quad : ∃ (s : Fin 6) (v q : F), ∀ a : Fin 7,
      ((b a s).val : F) = diskIndex s + v*a.val + q*(a.val:F)^2)
    (high : ∀ j : ℕ, 3 ≤ j → j < 7 → ∃! i, (b 1 i).val = j) :
    ∃ v : ℕ, v ≤ 2 ∧ ∀ a i, ((b a i).val : F) = diskIndex i + v*a.val := by
  obtain ⟨s,v,q,base⟩ := quad
  have shape (i) : ((b 1 i).val : F) = diskIndex i + v + q*diskIndex s/diskIndex i := by
    simpa using quad_spread rot base 1 i
  have zero : q*diskIndex s = 0 := by
    by_contra nz
    have sq := fixed_high nz shape high
    have h3 := sq 3 (by decide) (by decide)
    have h4 := sq 4 (by decide) (by decide)
    have h5 := sq 5 (by decide) (by decide)
    push_cast at h3 h4 h5
    have falseEq : (2:F) = 0 := by linear_combination h3 - 2*h4 + h5
    exact (by decide : (2:F) ≠ 0) falseEq
  have bound : v.val ≤ 2 := by
    by_contra! large
    obtain ⟨i,hi,_⟩ := high v.val large (ZMod.val_lt v)
    have eq := shape i
    rw [hi,ZMod.natCast_zmod_val,zero,zero_div,add_zero] at eq
    exact diskIndex_ne i (by linear_combination -eq)
  refine ⟨v.val,bound,?_⟩
  intro a i
  rw [ZMod.natCast_zmod_val,quad_spread rot base,zero,zero_mul,zero_div,add_zero]

theorem curve_exp_mod {u : L} (pu : IsPrimitiveRoot u 7) {a b : ℕ}
    (eq : (a : ZMod 7) = b) : u^a = u^b := by
  have e : a%7 = b%7 := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  have red (n : ℕ) : u^(n%7) = u^n := by
    conv_rhs => rw [←Nat.mod_add_div n 7,pow_add,pow_mul,pu.pow_eq_one,one_pow,mul_one]
  exact (red a).symm.trans ((congrArg (fun j => u^j) e).trans (red b))

/-- The complete affine label pattern on all 42 points. -/
theorem curve_six_affine {g h : ℚ[X]} (deg : g.natDegree = 6)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3))
    {u : L} (pu : IsPrimitiveRoot u 7) :
    ∃ (A : ℚ[X]) (R : ℝ) (t : Fin 7 → Fin 6 → L) (v : ℕ), v ≤ 2 ∧
      0 < R ∧ (∀ i, t 0 i = curveCenters A u i) ∧
      (∀ i j, i ≠ j → R < ‖t 0 i - t 0 j‖) ∧
      (∀ a i, aeval (t a i) g = u^a.val ∧
        aeval (t a i) h = u^(i.val+1) * (u^a.val)^v ∧ ‖t a i - t 0 i‖ ≤ R) ∧
      Function.Injective (fun p : Fin 7 × Fin 6 => t p.1 p.2) ∧
      ∀ a, (g.map (algebraMap ℚ L) - C (u^a.val)).roots = Finset.univ.val.map (t a) := by
  obtain ⟨A,R,t,pos,cent,atZero,values,inj,roots⟩ := curve_six_grid deg sm dv bad pu
  have labels (a i) : ∃ b : Fin 7, aeval (t a i) h = u^b.val := by
    obtain ⟨j,hj,e⟩ := pu.eq_pow_of_pow_eq_one (values a i).2.1
    exact ⟨⟨j,hj⟩,e.symm⟩
  choose b lab using labels
  have gt (a i) := (values a i).1
  have near (a i) := (values a i).2.2
  have sep (i j) (ne : i ≠ j) : R < ‖t 0 i - t 0 j‖ := by
    rw [(atZero i).1,(atZero j).1]; exact cent i j ne
  have nts (a i) : ‖t a i - t 0 i‖ ≤ R := by rw [(atZero i).1]; exact near a i
  have rot := curve_grid_rotation pu cent gt near roots deg
  have r0 : (g.map (algebraMap ℚ L) - C (1:L)).roots = Finset.univ.val.map (t 0) := by
    simpa using roots 0
  have low : h.natDegree < 18 := by
    have := (curve_singletons (by omega) (by omega) sm dv bad).1
    omega
  obtain ⟨s,v,q,quad⟩ := curve_quadratic_disk pu low pos sep gt nts r0 b lab
  have val0 := pu.pow_inj (b 0 s).isLt (by omega : s.val+1 < 7)
    ((lab 0 s).symm.trans (atZero s).2)
  have z0 : ((b 0 s).val : F) = diskIndex s := by rw [val0]; simp [diskIndex]
  simp only [z0] at quad
  have high := curve_high_unique deg sm dv bad pu (curve_disjoint_inj cent (near 1))
    (fun i => by simpa using gt 1 i) (lab 1)
  obtain ⟨w,le,aff⟩ := curve_affine_labels (curve_label_rotation pu lab rot)
    ⟨s,v,q,quad⟩ high
  refine ⟨A,R,t,w,le,pos,fun i => (atZero i).1,sep,?_,inj,roots⟩
  intro a i
  refine ⟨gt a i,?_,nts a i⟩
  rw [lab,←pow_mul,←pow_add]
  apply curve_exp_mod pu
  simpa [diskIndex,mul_comm] using aff a i

end
end A066023.Parametric
