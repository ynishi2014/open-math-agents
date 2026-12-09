import A066023Interval100
import A066023Interval200
import A066023Interval300
import A066023Interval400
import A066023Interval500
import A066023Interval600
import A066023Interval700
import A066023Interval800
import A066023Interval900
import A066023Interval1000
import A066023Interval1100
import A066023Interval1200
import A066023Interval1300
import A066023Interval1400
import A066023Interval1500
import A066023Interval1600
import A066023Interval1700
import A066023Interval1800
import A066023Interval1900
import A066023Interval2000
import A066023Interval2100
import A066023Interval2200
import A066023Interval2300
import A066023Interval2400
import A066023Interval2500
import A066023Interval2600
import A066023Interval2700
import A066023Interval2800
import A066023Interval2900
import A066023Interval3000
import A066023Interval3100
import A066023Interval3200
import A066023Interval3300
import A066023Interval3400
import A066023Interval3500
import A066023Interval3600
import A066023Interval3700
import A066023Interval3800
import A066023Interval3900
import A066023Interval4000
import A066023Interval4100
import A066023Interval4200
import A066023Interval4300
import A066023Interval4400
import A066023Interval4500
import A066023Interval4600
import A066023Interval4700
import A066023Interval4800
import A066023Interval4900
import A066023Interval5000
import A066023Minimum
import OMAStatements.S_oeis_a066023

/-! # A finite proof of Mathar's conjecture through 5000
The verification script derives the interval modules from the bundled Lucas certificates.
Each interval checks its primality certificates and every relevant residue in the Lean kernel.
-/

namespace A066023

theorem gap_through_5000 {n m : ℕ} (hn : 1 < n) (hN : n ≤ 5000) (lo : n < m) (hi : m < n^3) :
    ¬n^7+1 ∣ m^7+1 := by
  by_cases h100 : n ≤ 100
  · exact Finite.Interval100.gap (by omega) h100 lo hi
  by_cases h200 : n ≤ 200
  · exact Finite.Interval200.gap (by omega) h200 lo hi
  by_cases h300 : n ≤ 300
  · exact Finite.Interval300.gap (by omega) h300 lo hi
  by_cases h400 : n ≤ 400
  · exact Finite.Interval400.gap (by omega) h400 lo hi
  by_cases h500 : n ≤ 500
  · exact Finite.Interval500.gap (by omega) h500 lo hi
  by_cases h600 : n ≤ 600
  · exact Finite.Interval600.gap (by omega) h600 lo hi
  by_cases h700 : n ≤ 700
  · exact Finite.Interval700.gap (by omega) h700 lo hi
  by_cases h800 : n ≤ 800
  · exact Finite.Interval800.gap (by omega) h800 lo hi
  by_cases h900 : n ≤ 900
  · exact Finite.Interval900.gap (by omega) h900 lo hi
  by_cases h1000 : n ≤ 1000
  · exact Finite.Interval1000.gap (by omega) h1000 lo hi
  by_cases h1100 : n ≤ 1100
  · exact Finite.Interval1100.gap (by omega) h1100 lo hi
  by_cases h1200 : n ≤ 1200
  · exact Finite.Interval1200.gap (by omega) h1200 lo hi
  by_cases h1300 : n ≤ 1300
  · exact Finite.Interval1300.gap (by omega) h1300 lo hi
  by_cases h1400 : n ≤ 1400
  · exact Finite.Interval1400.gap (by omega) h1400 lo hi
  by_cases h1500 : n ≤ 1500
  · exact Finite.Interval1500.gap (by omega) h1500 lo hi
  by_cases h1600 : n ≤ 1600
  · exact Finite.Interval1600.gap (by omega) h1600 lo hi
  by_cases h1700 : n ≤ 1700
  · exact Finite.Interval1700.gap (by omega) h1700 lo hi
  by_cases h1800 : n ≤ 1800
  · exact Finite.Interval1800.gap (by omega) h1800 lo hi
  by_cases h1900 : n ≤ 1900
  · exact Finite.Interval1900.gap (by omega) h1900 lo hi
  by_cases h2000 : n ≤ 2000
  · exact Finite.Interval2000.gap (by omega) h2000 lo hi
  by_cases h2100 : n ≤ 2100
  · exact Finite.Interval2100.gap (by omega) h2100 lo hi
  by_cases h2200 : n ≤ 2200
  · exact Finite.Interval2200.gap (by omega) h2200 lo hi
  by_cases h2300 : n ≤ 2300
  · exact Finite.Interval2300.gap (by omega) h2300 lo hi
  by_cases h2400 : n ≤ 2400
  · exact Finite.Interval2400.gap (by omega) h2400 lo hi
  by_cases h2500 : n ≤ 2500
  · exact Finite.Interval2500.gap (by omega) h2500 lo hi
  by_cases h2600 : n ≤ 2600
  · exact Finite.Interval2600.gap (by omega) h2600 lo hi
  by_cases h2700 : n ≤ 2700
  · exact Finite.Interval2700.gap (by omega) h2700 lo hi
  by_cases h2800 : n ≤ 2800
  · exact Finite.Interval2800.gap (by omega) h2800 lo hi
  by_cases h2900 : n ≤ 2900
  · exact Finite.Interval2900.gap (by omega) h2900 lo hi
  by_cases h3000 : n ≤ 3000
  · exact Finite.Interval3000.gap (by omega) h3000 lo hi
  by_cases h3100 : n ≤ 3100
  · exact Finite.Interval3100.gap (by omega) h3100 lo hi
  by_cases h3200 : n ≤ 3200
  · exact Finite.Interval3200.gap (by omega) h3200 lo hi
  by_cases h3300 : n ≤ 3300
  · exact Finite.Interval3300.gap (by omega) h3300 lo hi
  by_cases h3400 : n ≤ 3400
  · exact Finite.Interval3400.gap (by omega) h3400 lo hi
  by_cases h3500 : n ≤ 3500
  · exact Finite.Interval3500.gap (by omega) h3500 lo hi
  by_cases h3600 : n ≤ 3600
  · exact Finite.Interval3600.gap (by omega) h3600 lo hi
  by_cases h3700 : n ≤ 3700
  · exact Finite.Interval3700.gap (by omega) h3700 lo hi
  by_cases h3800 : n ≤ 3800
  · exact Finite.Interval3800.gap (by omega) h3800 lo hi
  by_cases h3900 : n ≤ 3900
  · exact Finite.Interval3900.gap (by omega) h3900 lo hi
  by_cases h4000 : n ≤ 4000
  · exact Finite.Interval4000.gap (by omega) h4000 lo hi
  by_cases h4100 : n ≤ 4100
  · exact Finite.Interval4100.gap (by omega) h4100 lo hi
  by_cases h4200 : n ≤ 4200
  · exact Finite.Interval4200.gap (by omega) h4200 lo hi
  by_cases h4300 : n ≤ 4300
  · exact Finite.Interval4300.gap (by omega) h4300 lo hi
  by_cases h4400 : n ≤ 4400
  · exact Finite.Interval4400.gap (by omega) h4400 lo hi
  by_cases h4500 : n ≤ 4500
  · exact Finite.Interval4500.gap (by omega) h4500 lo hi
  by_cases h4600 : n ≤ 4600
  · exact Finite.Interval4600.gap (by omega) h4600 lo hi
  by_cases h4700 : n ≤ 4700
  · exact Finite.Interval4700.gap (by omega) h4700 lo hi
  by_cases h4800 : n ≤ 4800
  · exact Finite.Interval4800.gap (by omega) h4800 lo hi
  by_cases h4900 : n ≤ 4900
  · exact Finite.Interval4900.gap (by omega) h4900 lo hi
  exact Finite.Interval5000.gap (by omega) hN lo hi

theorem cube_through_5000 {n : ℕ} (hn : 1 < n) (hN : n ≤ 5000) :
    OMA.S_oeis_a066023.a n = n^3 :=
  cube_of_gap hn fun _ => gap_through_5000 hn hN

theorem minimum_le_admissible {n m : ℕ} (lo : n < m) (hd : n^7+1∣m^7+1) : OMA.S_oeis_a066023.a n ≤ m := by
  apply Nat.sInf_le
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_,by simpa [Nat.mul_comm] using hk⟩
  by_contra! bad
  have := Nat.mul_le_mul_left (n^7+1) bad
  have := Nat.pow_lt_pow_left lo (by decide : 7≠0)
  omega

end A066023
