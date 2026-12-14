import A066023CurveHigherBranch

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


variable {g h : ℚ[X]} {u : L} (D : HigherData g h u)

theorem HigherData.affine_one :
    ∃ (i : Fin 6) (v : ℕ) (l : L) (b : Fin 7 → L),
      v < 7 ∧ l ∈ ℚ⟮u⟯ ∧ l ≠ 0 ∧ (∀ j, j ≠ i → ‖l‖ < ‖D.c j-D.c i‖) ∧
      ∀ a, aeval (b a) g = u^a.val ∧ aeval (b a) h = u^(i.val+1) * (u^a.val)^v ∧
        ‖b a-D.c i‖ ≤ ‖l‖ ∧ (∀ x, aeval x g = u^a.val → ‖x-D.c i‖ ≤ ‖l‖ → x = b a) := by
  obtain ⟨i,l,lm,ln,M,size,_,deg,sep,extra⟩ := D.simple
  have ex (a : Fin 7) : ∃ y, aeval y g = u^a.val ∧ ‖y-D.c i‖ ≤ ‖l‖ ∧
      ∀ x, aeval x g = u^a.val → ‖x-D.c i‖ ≤ ‖l‖ → x = y := by
    obtain ⟨y,⟨gy,ny⟩,uniq⟩ := D.point M size ln deg a
    exact ⟨y,gy,ny,fun x gx nx => uniq x ⟨gx,nx⟩⟩
  choose b gt near uniq using ex
  obtain ⟨B,hc,far⟩ := D.branch i lm sep extra b gt near
  have sparse := D.sparse i _ far
  rw [←hc] at sparse
  have label (a) : ∃ f : Fin 7, aeval (b a) h = u^f.val := by
    obtain ⟨k,hk⟩ := D.dv
    have e := congrArg (aeval (b a)) hk
    have hv : (u^a.val)^7 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,D.pu.pow_eq_one,one_pow]
    simp only [map_sub,map_pow,map_one,map_mul,gt,hv,sub_self,zero_mul] at e
    obtain ⟨j,hj,e⟩ := D.pu.eq_pow_of_pow_eq_one (sub_eq_zero.mp e)
    exact ⟨⟨j,hj⟩,e.symm⟩
  choose f lab using label
  obtain ⟨v,aff⟩ := curve_sparse_affine D.pu B h f lab sparse
  have z := uniq 0 (D.c i) (by simp [(D.center _).1]) (by simp)
  have base : aeval (b 0) h = u^(i.val+1) := by rw [←z,(D.center _).2]
  have e0 := D.pu.pow_inj (f 0).isLt (by omega : i.val+1 < 7) ((lab 0).symm.trans base)
  refine ⟨i,v.val,l,b,v.val_lt,lm,ln,sep,fun a => ⟨gt a,?_,near a,uniq a⟩⟩
  rw [lab,←pow_mul,←pow_add]
  apply curve_exp_mod D.pu
  simpa [e0,mul_comm] using aff a

structure HigherGrid (g h : ℚ[X]) (u : L) extends HigherData g h u where
  R : ℝ
  v : ℕ
  t : Fin 7 → Fin 6 → L
  pos : 0 < R
  radius : ∃ x ∈ ℚ⟮u⟯, ‖x‖ = R
  slope : v < 7
  sep : ∀ i j, i ≠ j → R < ‖curveCenters A u i-curveCenters A u j‖
  gt : ∀ a i, aeval (t a i) g = u^a.val
  ht : ∀ a i, aeval (t a i) h = u^(i.val+1)*(u^a.val)^v
  nearC : ∀ a i, ‖t a i-curveCenters A u i‖ ≤ R
  uniq : ∀ a i x, aeval x g = u^a.val → ‖x-curveCenters A u i‖ ≤ R → x = t a i

theorem HigherData.affine : ∃ E : HigherGrid g h u, E.toHigherData = D := by
  obtain ⟨i,v,l,b,hv,lm,ln,sep,hb⟩ := D.affine_one
  have ex (a : Fin 7) (j : Fin 6) :
      ∃ z, aeval z g = u^a.val ∧ aeval z h = u^(j.val+1)*(u^a.val)^v ∧
        ‖z-D.c j‖ ≤ ‖l‖ ∧ ∀ x, aeval x g = u^a.val → ‖x-D.c j‖ ≤ ‖l‖ → x = z := by
    obtain ⟨r,rfl⟩ := exponent_transitive i j
    obtain ⟨m,rfl⟩ := rotateInput_surj r a
    obtain ⟨σ,su,iso⟩ := curve_rotation_exists D.pu (curve_primitive_pow D.pu r)
    have ctr : σ (D.c i) = D.c (exponentMul r i) := curve_centers_rotate D.pu D.A r σ su i
    obtain ⟨gx,hx,nx,uniq⟩ := hb m
    refine ⟨σ (b m),?_,?_,?_,?_⟩
    · rw [aeval_algHom_apply,gx,map_pow,su,curve_rotate_input D.pu]
    · rw [aeval_algHom_apply,hx,map_mul,map_pow,map_pow,map_pow,su,exponent_action D.pu,
        curve_rotate_input D.pu]
    · rw [←ctr,←map_sub,iso]; exact nx
    · intro x e near
      rw [←σ.apply_symm_apply x]
      apply congrArg σ
      apply uniq
      · apply σ.injective
        rw [←aeval_algHom_apply,σ.apply_symm_apply,e,map_pow,su,curve_rotate_input D.pu]
      · rw [←iso,map_sub,σ.apply_symm_apply,ctr]; exact near
  choose t gt ht near uniq using ex
  refine ⟨⟨D,‖l‖,v,t,norm_pos_iff.mpr ln,⟨l,lm,rfl⟩,hv,?_,gt,ht,near,uniq⟩,rfl⟩
  intro a j ne
  obtain ⟨r,rfl⟩ := exponent_transitive j i
  rw [←curve_isometry D.pu D.A r a j]
  exact sep _ (fun e => ne (exponent_injective r _ _ e))

theorem curve_higher_affine (lo : 8 ≤ g.natDegree) (hi : g.natDegree ≤ 9)
    (sm : h.natDegree ≤ 3*g.natDegree) (dv : g^7-1 ∣ h^7-1)
    (bad : ¬ (h=1 ∨ h=g ∨ h=g^2 ∨ h=g^3)) (pu : IsPrimitiveRoot u 7) :
    Nonempty (HigherGrid g h u) := by
  obtain ⟨E⟩ := curve_higher_data lo hi sm dv bad pu
  obtain ⟨G,_⟩ := E.affine
  exact ⟨G⟩

end
end A066023.Parametric
