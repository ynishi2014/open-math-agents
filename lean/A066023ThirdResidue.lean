import A066023SevenPrimes
import A066023ResidueReduction
namespace A066023

/-- For any two chosen residues, some prime other than seven must select a third. -/
theorem needs_third_cyclotomic_residue {n m : ℕ} (hn : 1 < n) (lo : n < m) (hi : m < n^3)
    (hd : n^7+1∣m^7+1) (i j : Fin 7) (hij : i<j) :
    ∃ p∈(cycloValue n).primeFactors, p≠7 ∧
      ¬(p:ℤ)^(cycloValue n).factorization p∣(m:ℤ)-Branches.rawRoot n i ∧
      ¬(p:ℤ)^(cycloValue n).factorization p∣(m:ℤ)-Branches.rawRoot n j :=
  Kronecker.needs_third_of_pair_covers two_labels_impossible seven_two_labels_impossible hn lo hi hd i j hij

theorem three_prime_factors_except_seven {n m : ℕ} (hn : 1 < n) (lo : n < m) (hi : m < n^3)
    (hd : n^7+1∣m^7+1) : 3 ≤ ((cycloValue n).primeFactors.erase 7).card := by
  by_contra! small
  have ha := minimum_le_admissible lo hd
  rw [cube_of_at_most_two_except_seven hn (by omega)] at ha
  omega

end A066023
