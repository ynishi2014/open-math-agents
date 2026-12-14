import A066023OutputSystem

/-! Read the three polynomials from the variables of the integer system. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

abbrev Vars (d : ℕ) := Fin (numVars d) → ℤ
variable {d : ℕ} {P : Bi} {V : Fin (numQ d) → Bi} {v : Vars d}

def decode (V : Fin (numQ d) → Bi) := Fintype.linearCombination ℤ (columnData V)

def readQ (v : Vars d) (i : Fin (numQ d)) := v (Fin.castAdd (numA d+numA d) i)
def read₀ (v : Vars d) (i : Fin (numA d)) :=
  v (Fin.natAdd (numQ d) (Fin.castAdd (numA d) i))
def read₁ (v : Vars d) (i : Fin (numA d)) :=
  v (Fin.natAdd (numQ d) (Fin.natAdd (numA d) i))
def auxPoly (u : Fin (numA d) → ℤ) : ℤ[X] := ∑ i, u i • X^i.val

theorem decode_eq (V : Fin (numQ d) → Bi) (v : Vars d) :
    decode V v = (∑ i, readQ v i • V i, auxPoly (read₀ v), auxPoly (read₁ v)) := by
  rw [decode,Fintype.linearCombination_apply,Fin.sum_univ_add,Fin.sum_univ_add
    (a := numA d) (b := numA d)]
  simp only [columnData,Fin.addCases_left,Fin.addCases_right]
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,readQ,read₀,read₁,auxPoly]

theorem auxPoly_coeff (u : Fin (numA d) → ℤ) (i : Fin (numA d)) :
    (auxPoly u).coeff i.val = u i := by
  rw [auxPoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
  · simp [coeff_X_pow]
  intro j _ h
  rw [coeff_smul,coeff_X_pow,if_neg (mt Fin.ext (Ne.symm h)),smul_zero]

theorem auxPoly_degree (u : Fin (numA d) → ℤ) : (auxPoly u).natDegree ≤ 5*d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_smul_le ..).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ i.isLt

theorem decode_injective (hi : LinearIndependent ℤ V) : Function.Injective (decode V) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  rw [decode_eq] at h
  have hq := Fintype.linearIndependent_iff.mp hi (readQ v) (congrArg Prod.fst h)
  have h₀ : auxPoly (read₀ v) = 0 := congrArg (fun z : Packet => z.2.1) h
  have h₁ : auxPoly (read₁ v) = 0 := congrArg (fun z : Packet => z.2.2) h
  funext i
  induction i using Fin.addCases with
  | left i => exact hq i
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      change read₀ v i = 0
      rw [← auxPoly_coeff (read₀ v) i,h₀,coeff_zero]
    | right i =>
      change read₁ v i = 0
      rw [← auxPoly_coeff (read₁ v) i,h₁,coeff_zero]

theorem decode_test (hv : (layerMatrix P V).mulVec v = 0) (i : Fin (numRows d)) :
    rowValue P d (decode V v) i = 0 := by
  change rowTest P d i (decode V v) = 0
  rw [decode,Fintype.linearCombination_apply,map_sum]
  have he := congrFun hv i
  rw [Matrix.mulVec,dotProduct] at he
  simpa only [map_smul,smul_eq_mul,layerMatrix,Matrix.of_apply,Pi.zero_apply,mul_comm] using he

end A066023.OutputDegree

