import A066023TwoPrimeReduction
import A066023Pair04
import A066023Pair05
import A066023Pair06
import A066023Pair14
import A066023Pair15
import A066023Pair16
import A066023Pair24
import A066023Pair25
import A066023Pair26
import A066023Pair34
import A066023Pair35
import A066023Pair36
import A066023Pair45
import A066023Pair46
import A066023Pair56

namespace A066023
open _root_.A066023.Kronecker OMA.S_oeis_a066023
theorem two_labels_impossible (i j : Fin 7) (hij : i<j) (w : Candidate i.val j.val) : False := by
  fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
  · exact Candidate.not_low (i:=(0:Fin 4)) (j:=(1:Fin 4)) (by decide) w
  · exact Candidate.not_low (i:=(0:Fin 4)) (j:=(2:Fin 4)) (by decide) w
  · exact Candidate.not_low (i:=(0:Fin 4)) (j:=(3:Fin 4)) (by decide) w
  · exact gap04 w
  · exact gap05 w
  · exact gap06 w
  · exact Candidate.not_low (i:=(1:Fin 4)) (j:=(2:Fin 4)) (by decide) w
  · exact Candidate.not_low (i:=(1:Fin 4)) (j:=(3:Fin 4)) (by decide) w
  · exact gap14 w
  · exact gap15 w
  · exact gap16 w
  · exact Candidate.not_low (i:=(2:Fin 4)) (j:=(3:Fin 4)) (by decide) w
  · exact gap24 w
  · exact gap25 w
  · exact gap26 w
  · exact gap34 w
  · exact gap35 w
  · exact gap36 w
  · exact gap45 w
  · exact gap46 w
  · exact gap56 w

/-- A066023 holds whenever the fourteenth cyclotomic value has at most two distinct prime factors. -/
theorem cube_of_at_most_two {n : ℕ} (hn : 1 < n) (hc : (cycloValue n).primeFactors.card ≤ 2) : a n=n^3 := by
  exact cube_of_pair_cover two_labels_impossible hn hc
end A066023
