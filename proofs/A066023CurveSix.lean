import A066023CurveLocalOutput

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField

variable {g h : ℚ[X]} {u : L}
variable {D : SixGrid g h u} {W : L[X]} (B : CurveCluster D W)
include B in

theorem CurveCluster.impossible (pu : IsPrimitiveRoot u 7) (small : W.natDegree ≤ 17)
    (out : ∀ a i, W.eval (D.t a i) =
      curveIn (curveKappa pu i) * (u^a.val)^D.v) : False := by
  obtain ⟨μ,_,he⟩ := B.input_unit pu
  obtain ⟨z,inj,fact⟩ := B.input_reductions pu he
  obtain ⟨Pdeg,mono⟩ := B.input_degrees μ
  obtain ⟨Q,d,qe,nz,dq,grow⟩ :=
    curve_growth_prod pu B.origin B.scale B.scale_ne W.roots
  obtain ⟨dr,dm⟩ := curve_growth_degrees pu grow
  have count : 6 * (enlargedRoots W.roots B.origin ‖B.scale‖ ‖u-1‖).card ≤
      17 * B.group.card := B.budget
  have bd : 6*(Q.map curveRed).natDegree ≤ 17*B.group.card :=
    (Nat.mul_le_mul_left 6 dr).trans count
  have bm : 6*(Q.map curveMod).natDegree ≤ 17*B.group.card+30 := by omega
  have bt : (Q.map curveMod).natDegree ≤ 17 :=
    natDegree_map_le.trans (dq.trans ((card_roots' W).trans small))
  let y := (W.leadingCoeff * d) * (curveIn μ)^D.v
  have compare (i) (hi : i ∈ B.group) (a) :
      y * curveIn (Q.eval (B.point hi a)) = curveIn (curveKappa pu i) *
        curveIn ((B.product+C μ).eval (B.point hi a))^D.v := by
    have e := (IsAlgClosed.splits W).eval_eq_prod_roots
      (B.origin+B.scale*curveIn (B.point hi a))
    rw [qe,B.point_eval,out] at e
    rw [he,mul_pow]
    unfold y
    linear_combination -(curveIn μ)^D.v * e
  exact B.output_normal pu inj fact nz bd bm bt compare Pdeg mono

/-- No nonstandard solution realizes the six-disk affine pattern. -/
theorem curve_grid_impossible (pu : IsPrimitiveRoot u 7)
    (dg : g.natDegree = 6) (dh : h.natDegree ≤ 17) (grid : SixGrid g h u) : False := by
  let G := g.map (algebraMap ℚ L)
  let H := h.map (algebraMap ℚ L)
  let P := C (u-1)⁻¹ * (H-G^grid.v)
  have dp : P.natDegree ≤ 17 := by
    apply (natDegree_C_mul_le ..).trans
    apply (natDegree_sub_le ..).trans
    apply max_le
    · unfold H; rw [natDegree_map]; exact dh
    · unfold G
      rw [natDegree_pow,natDegree_map,dg]
      have := grid.low
      omega
  have out (a i) : P.eval (grid.t a i) =
      curveIn (curveKappa pu i) * (u^a.val)^grid.v := by
    unfold P H G
    rw [curveKappa_val,eval_mul,eval_C,eval_sub,eval_pow,eval_map_algebraMap,
      eval_map_algebraMap,grid.ht,grid.gt,div_eq_mul_inv]
    ring
  obtain ⟨cluster⟩ := curve_cluster_exists pu grid P dp
  exact cluster.impossible pu dp out

/-- Full classification for a rational input polynomial of degree six. -/
theorem classification_degree_six {G H : ℚ[X]} (deg : G.natDegree = 6)
    (sm : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 := by
  by_contra bad
  obtain ⟨ζ,pr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L 7
  obtain ⟨grid⟩ := curve_six_grid_exists deg sm dv bad pr
  have strict := (curve_singletons (by omega) (by omega) sm dv bad).1
  exact curve_grid_impossible pr deg (by omega) grid

theorem classification_degree_six_plus {g f : ℚ[X]} (deg : g.natDegree = 6)
    (sm : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 := by
  have d : (-g)^7-1 ∣ (-f)^7-1 := by
    obtain ⟨q,e⟩ := dv
    exact ⟨q,by linear_combination -e⟩
  rcases classification_degree_six (by simpa using deg) (by simpa using sm) d with h|h|h|h
  · left; linear_combination -h
  · right; left; exact neg_inj.mp h
  · right; right; left; linear_combination -h
  · right; right; right; linear_combination -h

end
end A066023.Parametric
