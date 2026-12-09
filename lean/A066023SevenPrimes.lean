import A066023SevenReduction
import A066023TwoPrimes
import A066023SevenPair04
import A066023SevenPair05
import A066023SevenPair06
import A066023SevenPair14
import A066023SevenPair15
import A066023SevenPair16
import A066023SevenPair24
import A066023SevenPair25
import A066023SevenPair26
import A066023SevenPair34
import A066023SevenPair35
import A066023SevenPair36
import A066023SevenPair45
import A066023SevenPair46
import A066023SevenPair56

namespace A066023
open _root_.A066023.Kronecker OMA.S_oeis_a066023
theorem seven_two_labels_impossible (i j : Fin 7) (hij : i<j) (w : SevenCandidate i.val j.val) : False := by
  fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
  · exact SevenCandidate.not_low (i:=(0:Fin 4)) (j:=(1:Fin 4)) (by decide) w
  · exact SevenCandidate.not_low (i:=(0:Fin 4)) (j:=(2:Fin 4)) (by decide) w
  · exact SevenCandidate.not_low (i:=(0:Fin 4)) (j:=(3:Fin 4)) (by decide) w
  · exact sevenGap04 w
  · exact sevenGap05 w
  · exact sevenGap06 w
  · exact SevenCandidate.not_low (i:=(1:Fin 4)) (j:=(2:Fin 4)) (by decide) w
  · exact SevenCandidate.not_low (i:=(1:Fin 4)) (j:=(3:Fin 4)) (by decide) w
  · exact sevenGap14 w
  · exact sevenGap15 w
  · exact sevenGap16 w
  · exact SevenCandidate.not_low (i:=(2:Fin 4)) (j:=(3:Fin 4)) (by decide) w
  · exact sevenGap24 w
  · exact sevenGap25 w
  · exact sevenGap26 w
  · exact sevenGap34 w
  · exact sevenGap35 w
  · exact sevenGap36 w
  · exact sevenGap45 w
  · exact sevenGap46 w
  · exact sevenGap56 w

/-- A066023 holds whenever the fourteenth cyclotomic value has at most two distinct prime factors other than seven. -/
theorem cube_of_at_most_two_except_seven {n : ℕ} (hn : 1 < n) (hc : ((cycloValue n).primeFactors.erase 7).card ≤ 2) : a n=n^3 := by
  exact cube_of_seven_pair_cover cube_of_at_most_two seven_two_labels_impossible hn hc
end A066023
