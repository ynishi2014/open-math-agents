import A066023CurveIntegers

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

theorem curve_coprime_unit_eval {R : Type*} [CommRing R] (P : R[X]) (x : R)
    (unit : IsUnit (P.eval x)) : IsCoprime (X-C x) P := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (P-C (P.eval x)) x by simp [IsRoot])
  obtain ⟨z,hz⟩ := (unit.map (C : R →+* R[X])).exists_left_inv
  refine ⟨-z*q,z,?_⟩
  linear_combination z * hq + hz

variable {O : Type*} [CommRing O] [IsDomain O]

def localFactor (x : Fin 7 → O) := ∏ a, (X-C (x a))

theorem curve_local_div {x : Fin 7 → O} (inj : Function.Injective x)
    {P : O[X]} (roots : ∀ a, P.eval (x a) = 0) : localFactor x ∣ P := by
  let f := algebraMap O (FractionRing O)
  have finj : Function.Injective f := IsFractionRing.injective _ _
  apply (Polynomial.map_dvd_map f finj (monic_prod_X_sub_C x _)).mp
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (finj.comp inj))
  intro a
  apply dvd_iff_isRoot.mpr
  change (P.map f).eval (f (x a)) = 0
  rw [eval_map,eval₂_at_apply,roots,map_zero]

/-- In any characteristic-seven reduction, the seven points on a branch
give a pure seventh power. This uses the input identity and coprimality,
without differentiating a lifted factor. -/
theorem curve_local_factor_reduction {S : Type*} [CommRing S] [Nontrivial S] [CharP S 7]
    (ρ : O →+* S) {x : Fin 7 → O} (inj : Function.Injective x)
    {P Q : O[X]} {c d : O} (base : P-C d = (X-C c)*Q)
    (eq : ∀ a, (P.eval (x a))^7 = d^7)
    (unit : ∀ a, IsUnit (Q.eval (x a))) :
    (localFactor x).map ρ = X^7 - C ((ρ c)^7) := by
  have cop : IsCoprime (localFactor x) Q :=
    IsCoprime.prod_left (fun a _ => curve_coprime_unit_eval Q _ (unit a))
  have div : localFactor x ∣ P^7-(C d)^7 := by
    apply curve_local_div inj
    intro a
    rw [eval_sub,eval_pow,eval_pow,eval_C,eq,sub_self]
  have md := Polynomial.map_dvd ρ div
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,←sub_pow_char,
    ←Polynomial.map_sub,base,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,mul_pow] at md
  have mc : IsCoprime ((localFactor x).map ρ) (Q.map ρ) := cop.map (mapRingHom ρ)
  have dv : (localFactor x).map ρ ∣ (X-C (ρ c))^7 :=
    (IsCoprime.pow_right (n := 7) mc).dvd_of_dvd_mul_right md
  have mono : (localFactor x).Monic := monic_prod_X_sub_C x _
  have d7 : (localFactor x).natDegree = 7 := by
    unfold localFactor
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)]
    simp
  rw [map_pow (C : S →+* S[X]),←sub_pow_char]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (mono.map ρ) ((monic_X_sub_C _).pow _) dv
  rw [mono.natDegree_map,d7]
  exact (natDegree_pow_le ..).trans (by rw [natDegree_X_sub_C])

/-- A multiple of the local input factor has the required congruence
after reducing the normalized output polynomial. -/
theorem curve_local_output {S : Type*} [CommRing S] (ρ : O →+* S)
    {x : Fin 7 → O} (inj : Function.Injective x)
    {P V : O[X]} {v : ℕ} {κ : O} {z : S}
    (pure : (localFactor x).map ρ = X^7-C z)
    (eq : ∀ a, V.eval (x a) = κ * (P.eval (x a))^v) :
    X^7-C z ∣ V.map ρ - C (ρ κ) * (P.map ρ)^v := by
  have dv : localFactor x ∣ V-C κ*P^v := by
    apply curve_local_div inj
    intro a
    rw [eval_sub,eval_mul,eval_C,eval_pow,eq,sub_self]
  simpa only [pure,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow]
    using Polynomial.map_dvd ρ dv

end
end A066023.Parametric
