import A066023OutputSlices
import A066023OutputScaledBox

/-! Matrix of the 2d overweight coefficients and the 12d+3 equations
matching the two highest layers. -/

noncomputable section
open Polynomial Finset
namespace A066023.OutputDegree

abbrev numQ (d : ℕ) := 4*(2*d)+4
abbrev numA (d : ℕ) := 5*d+1
abbrev numVars (d : ℕ) := numQ d + (numA d + numA d)
abbrev numRows (d : ℕ) := 2*d + ((6*d+2)+(6*d+1))
abbrev level (d : ℕ) := 6*(2*d)+2
abbrev Packet := Bi × ℤ[X] × ℤ[X]
abbrev columnBound (d : ℕ) := (2*(2*d))^(96*(2*d))

variable {d : ℕ} {P : Bi} {V : Fin (numQ d) → Bi} {S : Finset ℕ}

def columnData (V : Fin (numQ d) → Bi) : Fin (numVars d) → Packet :=
  Fin.addCases (fun i => (V i,0,0))
    (Fin.addCases (fun i => (0,X^i.val,0)) (fun i => (0,0,X^i.val)))

def rhs₀ (P : Bi) (z : Packet) := slice P (wt P) 0 * z.2.1
def rhs₁ (P : Bi) (z : Packet) := slice P (wt P) 1 * z.2.1 + slice P (wt P) 0 * z.2.2

def rowValue (P : Bi) (d : ℕ) (z : Packet) : Fin (numRows d) → ℤ :=
  Fin.addCases (fun i => sample z.1 (level d+1) 0 (3*i.val+2))
    (Fin.addCases (fun j => (slice z.1 (level d) 0 - rhs₀ P z).coeff j.val)
      (fun j => (slice z.1 (level d) 1 - rhs₁ P z).coeff j.val))

def rowTest (P : Bi) (d : ℕ) (i : Fin (numRows d)) : Packet →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun z => rowValue P d z i
    map_zero' := by
      induction i using Fin.addCases with
      | left => simp [rowValue,sample]
      | right j =>
        induction j using Fin.addCases <;> simp [rowValue,rhs₀,rhs₁,slice_zero]
    map_add' := by
      intro x y
      induction i using Fin.addCases with
      | left =>
        simp only [rowValue,Fin.addCases_left,sample,Prod.fst_add,coeff_add]
        split <;> simp
      | right j =>
        induction j using Fin.addCases <;>
          simp [rowValue,rhs₀,rhs₁,slice_add,mul_add,coeff_add,coeff_sub] <;> ring }

def layerMatrix (P : Bi) (V : Fin (numQ d) → Bi) :
    Matrix (Fin (numRows d)) (Fin (numVars d)) ℤ :=
  Matrix.of fun i j => rowTest P d i (columnData V j)

theorem layerMatrix_left (P : Bi) (hV : CycleFamily S (2*d) V)
    (i : Fin (numRows d)) (j : Fin (numQ d)) :
    (layerMatrix P V i (Fin.castAdd (numA d + numA d) j)).natAbs ≤ columnBound d := by
  have he := (height_le_mass _).trans (hV.2 j).2.1
  change (rowValue P d (columnData V (Fin.castAdd (numA d+numA d) j)) i).natAbs ≤ _
  simp only [columnData,Fin.addCases_left]
  induction i using Fin.addCases with
  | left i =>
    simp only [rowValue,Fin.addCases_left,sample]
    split
    · exact (coeff_le_height ..).trans he
    · simp
  | right i =>
    induction i using Fin.addCases <;>
      simp only [rowValue,Fin.addCases_right,Fin.addCases_left,rhs₀,rhs₁,mul_zero,add_zero,sub_zero]
      <;> exact (slice_height ..).trans he

theorem slice_shift (P : Bi) (l k j : ℕ) :
    ((slice P (wt P) l * X^k).coeff j).natAbs ≤ height P := by
  rw [coeff_mul_X_pow']
  split
  · exact slice_height ..
  · simp

theorem layerMatrix_right (hd : 0 < d) (P : Bi) (V : Fin (numQ d) → Bi)
    (i : Fin (numRows d)) (j : Fin (numA d + numA d)) :
    (layerMatrix P V i (Fin.natAdd (numQ d) j)).natAbs ≤ columnBound d * height P := by
  have hp : 0 < columnBound d := by unfold columnBound; positivity
  apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
  change (rowValue P d (columnData V (Fin.natAdd (numQ d) j)) i).natAbs ≤ _
  induction j using Fin.addCases <;>
    simp only [columnData,Fin.addCases_left,Fin.addCases_right] <;>
    induction i using Fin.addCases with
  | left => simp [rowValue,sample]
  | right i =>
    induction i using Fin.addCases <;>
      simp [rowValue,rhs₀,rhs₁,slice_zero] <;> exact slice_shift ..

end A066023.OutputDegree

