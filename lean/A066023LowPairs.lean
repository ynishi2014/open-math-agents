import A066023Branches

/-!
# Pairs of low-degree cyclotomic residues

When n < m < n³, no pair among −1, n, −n², n³ accounts for all of
Φ₁₄(n). This statement only uses the cyclotomic factor of n⁷+1.
-/

namespace A066023.LowPairs

def r (x : ℤ) : Fin 4 → ℤ := ![-1,x,-x^2,x^3]

private def leftEnd (x : ℤ) : Fin 3 → ℤ := ![-1,-1,x]
private def rightEnd (x : ℤ) : Fin 3 → ℤ := ![x,-x^2,-x^2]
private def scale : Fin 3 → ℤ := ![8,2,1]
private def lowerSquare (x : ℤ) : Fin 3 → ℤ :=
  ![16*x^3-8*x^2+6*x-5,4*x^3-2*x^2+2*x-2,2*x^3-x^2+x]

private theorem between (a : ℕ) (i : Fin 3) :
    let x := (a:ℤ)+7
    let z := lowerSquare x i
    let d := scale i^2*((leftEnd x i-rightEnd x i)^2+4*Branches.phi x)
    0 ≤ z ∧ z^2 < d ∧ d < (z+1)^2 := by
  fin_cases i <;> simp [lowerSquare,scale,leftEnd,rightEnd,Branches.phi] <;>
    refine ⟨?_,?_,?_⟩
  all_goals first | apply sub_nonneg.mp | apply sub_pos.mp
  all_goals ring_nf
  all_goals positivity

private theorem no_intermediate_square {z w : ℤ} (hz : 0 ≤ z) (h1 : z^2 < w^2) (h2 : w^2 < (z+1)^2) : False := by
  by_cases h : |w| ≤ z
  · have hq := pow_le_pow_left₀ (abs_nonneg w) h 2
    rw [sq_abs] at hq
    omega
  · have hq := pow_le_pow_left₀ (show 0 ≤ z+1 by omega) (show z+1 ≤ |w| by omega) 2
    rw [sq_abs] at hq
    omega

private theorem low {x m : ℤ} (a : ℕ) (hx : x=(a:ℤ)+7) (hl : x < m) (hr : m < x^3) (i : Fin 3) :
    ¬Branches.phi x ∣ (m-leftEnd x i)*(m-rightEnd x i) := by
  intro hd
  let l := leftEnd x i
  let r' := rightEnd x i
  have limits : -x^2 ≤ l ∧ l ≤ x ∧ -x^2 ≤ r' ∧ r' ≤ x := by
    fin_cases i <;> norm_num [l,r',leftEnd,rightEnd,hx] <;> repeat' apply And.intro
    all_goals try simp only [abs_of_nonneg (show 0 ≤ (a:ℤ)+7 by positivity)]
    all_goals nlinarith [sq_nonneg (a:ℤ),Int.natCast_nonneg a]
  have hp : 0 < (m-l)*(m-r') := mul_pos (by omega) (by omega)
  have upper : (x^3+x^2)^2 < 2*Branches.phi x := by
    rw [hx];unfold Branches.phi;apply sub_pos.mp;ring_nf;positivity
  have bound : (m-l)*(m-r') < 2*Branches.phi x := by
    apply lt_of_le_of_lt _ upper
    rw [pow_two]
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have equal : (m-l)*(m-r')=Branches.phi x := by
    obtain ⟨k,hk⟩ := hd
    change (m-l)*(m-r')=Branches.phi x*k at hk
    have hphi : 0 < Branches.phi x := by rw [hx];unfold Branches.phi;ring_nf;positivity
    have hk1 : 0 < k := pos_of_mul_pos_right (hk ▸ hp) hphi.le
    have hk2 : k < 2 := by
      apply (mul_lt_mul_iff_right₀ hphi).mp
      rw [←hk,mul_comm (Branches.phi x)]
      exact bound
    have : k=1 := by omega
    simpa [this] using hk
  let z := lowerSquare x i
  let d := scale i^2*((l-r')^2+4*Branches.phi x)
  have ranges : 0 ≤ z ∧ z^2 < d ∧ d < (z+1)^2 := by
    simpa [z,d,l,r',hx] using between a i
  have eq : d=(scale i*(2*m-l-r'))^2 := by
    dsimp [d];rw [←equal];ring
  rw [eq] at ranges
  exact no_intermediate_square ranges.1 ranges.2.1 ranges.2.2

private theorem cubic {x m y : ℤ} (a : ℕ) (hx : x=(a:ℤ)+7) (hl : x < m) (hr : m < x^3)
    (hy : -x^2 ≤ y) (hy' : y ≤ x) : ¬Branches.phi x ∣ (m-y)*(m-x^3) := by
  intro hd
  have hpow : (x^3+x^2)^2 < 4*Branches.phi x := by
    rw [hx];unfold Branches.phi;apply sub_pos.mp;ring_nf;positivity
  have he : (x^3-y)^2 ≤ (x^3+x^2)^2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have hsize := sq_nonneg (2*m-x^3-y)
  have hpos : 0 < (m-y)*(x^3-m) := mul_pos (by omega) (by omega)
  have hd' : Branches.phi x∣(m-y)*(x^3-m) := by
    rw [show (m-y)*(x^3-m) = -((m-y)*(m-x^3)) by ring]
    exact dvd_neg.mpr hd
  have hle := Int.le_of_dvd hpos hd'
  nlinarith only [hpow,he,hsize,hle]

private theorem small : ∀ n : Fin 7, ∀ m : Fin 216, ∀ i j : Fin 4,
    2 ≤ n.val → n.val < m.val → m.val < n.val^3 → i < j →
    ¬ Branches.phi n.val ∣ ((m.val:ℤ)-r n.val i)*((m.val:ℤ)-r n.val j) := by decide +kernel

/-- A common congruence on any two of the four lowest signed powers is insufficient for an interior root. -/
theorem no_pair {n m : ℕ} (hn : 1 < n) (hl : n < m) (hr : m < n^3)
    (i j : Fin 4) (hij : i < j) : ¬ Branches.phi n ∣ ((m:ℤ)-r n i)*((m:ℤ)-r n j) := by
  by_cases h7 : 7 ≤ n
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h7
    have hx : (n:ℤ)=(a:ℤ)+7 := by rw [ha];push_cast;ring
    have h1 : (n:ℤ) < m := by exact_mod_cast hl
    have h2 : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast hr
    have hminus : -(n:ℤ)^2 ≤ -1 := by rw [hx];nlinarith [sq_nonneg (a:ℤ)]
    have hsmall : -((n:ℤ)^2) ≤ n := by nlinarith [sq_nonneg (n:ℤ),Int.natCast_nonneg n]
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
    · exact low a hx h1 h2 0
    · exact low a hx h1 h2 1
    · exact cubic a hx h1 h2 hminus (show (-1:ℤ) ≤ n by omega)
    · exact low a hx h1 h2 2
    · exact cubic a hx h1 h2 hsmall le_rfl
    · exact cubic a hx h1 h2 le_rfl hsmall
  · have hn6 : n ≤ 6 := by omega
    have hm216 : m < 216 := hr.trans_le (Nat.pow_le_pow_left hn6 3)
    exact small ⟨n,by omega⟩ ⟨m,hm216⟩ i j hn hl hr hij

end A066023.LowPairs
