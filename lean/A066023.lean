import A066023Minimum

/-!
# Partial results for OEIS A066023

For n > 1, Mathar conjectures that the least m with m⁷ + 1 = k(n⁷ + 1)
for an integer k > 1 is n³. Source: https://oeis.org/A066023.
The statement at https://lefttosolve.com/p/oeis-a066023 uses the same minimum.
-/

namespace A066023

/-- Check only the possible remainders of m modulo n+1, then scan their lifts. -/
private def row (n : ℕ) : Bool :=
  (List.range (n+1)).all fun r =>
    (r^7+1) % (n+1) != 0 ||
      (List.range (n^2+1)).all fun q =>
        let m := (n+1)*q+r
        decide (m ≤ n) || decide (n^3 ≤ m) || (m^7+1) % (n^7+1) != 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 51).all row = true := by decide +kernel

theorem finite_gap {n m : ℕ} (hn : n ≤ 50) (hlo : n < m) (hhi : m < n^3) :
    ¬ (n^7+1 ∣ m^7+1) := by
  intro h
  have hlinear : n+1 ∣ n^7+1 := by
    exact_mod_cast (show (n : ℤ) + 1 ∣ (n : ℤ)^7 + 1 by
      simpa using (show Odd 7 by decide).add_dvd_pow_add_pow (n : ℤ) 1)
  let r := m % (n+1)
  let q := m / (n+1)
  have hr : r < n+1 := Nat.mod_lt _ (by omega)
  have hq : q ≤ n^2 := by
    apply Nat.div_le_of_le_mul
    have : n^3 ≤ (n+1)*n^2 := by nlinarith
    omega
  have hre : (n+1)*q + r = m := by
    simpa [r, q, Nat.add_comm] using Nat.mod_add_div m (n+1)
  have hmod : (r^7+1) % (n+1) = 0 := by
    simpa [Nat.ModEq] using (((Nat.mod_modEq m (n+1)).pow 7).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (hlinear.trans h))
  have hnrow := List.all_eq_true.mp rows n (List.mem_range.mpr (by omega))
  have hrrow := List.all_eq_true.mp hnrow r (List.mem_range.mpr hr)
  simp [hmod] at hrrow
  have hmrow := hrrow q (by omega)
  simp [hre, Nat.not_le.mpr hlo, Nat.not_le.mpr hhi, Nat.dvd_iff_mod_eq_zero.mp h] at hmrow

/-- A candidate with m/n² = a/b forces n⁷+1 to divide the much smaller
a⁷+b⁷. The fraction need not be in lowest terms. -/
theorem square_ratio_dvd {n m a b : ℕ} (hab : b*m = a*n^2)
    (hd : n^7+1 ∣ m^7+1) : n^7+1 ∣ a^7+b^7 := by
  obtain ⟨k,hk⟩ := hd
  have he := congrArg (fun x : ℕ => x^7) hab
  simp only [mul_pow] at he
  exact_mod_cast (show (n:ℤ)^7+1 ∣ (a:ℤ)^7+(b:ℤ)^7 by
    have e : (b:ℤ)^7*m^7 = (a:ℤ)^7*((n:ℤ)^2)^7 := by exact_mod_cast he
    have h : (m:ℤ)^7+1 = ((n:ℤ)^7+1)*k := by exact_mod_cast hk
    refine ⟨(b:ℤ)^7*k-(a:ℤ)^7*((n:ℤ)^7-1), ?_⟩
    linear_combination (b:ℤ)^7*h - e)

/-- In particular there is no interior candidate divisible by n². -/
theorem no_square_multiple {n t : ℕ} (h : t < n) : ¬ (n^7+1 ∣ (t*n^2)^7+1) := by
  intro hd
  have hv := square_ratio_dvd (a := t) (b := 1) (by simp) hd
  simp only [one_pow] at hv
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hv
  have hlt := Nat.pow_lt_pow_left h (by decide : 7 ≠ 0)
  omega

/-- An admissible m whose base-n digits are b and r restricts the quotient k:
k is congruent to r^7+1 modulo n. -/
theorem quotient_residue {n b r k : ℕ}
    (hk : (n*b+r)^7+1 = (n^7+1)*k) : r^7+1 ≡ k [MOD n] := by
  have hbase : n*b+r ≡ r [MOD n] := Nat.ModEq.modulus_mul_add
  have hseven : n^7 ≡ 0 [MOD n] := (dvd_pow_self n (by decide : 7 ≠ 0)).modEq_zero_nat
  calc
    r^7+1 ≡ (n*b+r)^7+1 [MOD n] := ((hbase.pow 7).add_right 1).symm
    _ = (n^7+1)*k := hk
    _ ≡ k [MOD n] := by simpa using (hseven.add_right 1).mul_right k

/-- With m = (n+1)t-1, any interior solution with t=u+1 forces
n + u^7 + 1 < (u+2)^7. In particular each fixed t leaves only finitely many n. -/
theorem linear_gap {n u : ℕ} (hu : 0 < u)
    (hd : n^7+1 ∣ (n*(u+1)+u)^7+1) : n + u^7 + 1 < (u+2)^7 := by
  have grow : u^7+7*u+128 ≤ (u+2)^7 := by ring_nf; omega
  by_cases hn : u < n
  · obtain ⟨k,hk⟩ := hd
    have hp : u^7 < n^7 := Nat.pow_lt_pow_left hn (by decide)
    have hg : u^7+2 ≤ (u+1)^7 := by ring_nf; omega
    have ha : (u^7+2)*n^7 ≤ (n*(u+1)+u)^7 := by
      calc
        _ ≤ (u+1)^7*n^7 := Nat.mul_le_mul_right _ hg
        _ = (n*(u+1))^7 := by ring
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 7
    have hlow : u^7+1 < k := by
      by_contra! h
      have := Nat.mul_le_mul_left (n^7+1) h
      nlinarith only [this, hk, ha, hp]
    have hb : (n*(u+1)+u)^7 < (n*(u+2))^7 := by
      apply Nat.pow_lt_pow_left _ (by decide)
      nlinarith only [hn]
    have hhigh : k < (u+2)^7 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left (n^7+1) h
      rw [mul_pow] at hb
      have hone : 0 < (u+2)^7 := by positivity
      nlinarith only [hmul, hk, hb, hone]
    have hdiv := (Nat.modEq_iff_dvd' hlow.le).mp (quotient_residue hk)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlow) hdiv
    omega
  · omega

private def slopeBound (u : ℕ) := (u+2)^7 - u^7

private def chunkClear (u j : ℕ) : Bool :=
  (List.range 128).all fun i =>
    let n := 128*j+i
    n ≤ 50 || ((n*(u+1)+u)^7+1) % (n^7+1) != 0

private def slopeClear (u : ℕ) : Bool :=
  (List.range (slopeBound u / 128 + 1)).all (chunkClear u)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem slopes : (List.range' 1 4).all slopeClear = true := by decide +kernel

theorem slope_search {u n : ℕ} (hu : 1 ≤ u) (hu' : u ≤ 4)
    (hn : 50 < n) (hbound : n < slopeBound u) :
    ¬ (n^7+1 ∣ (n*(u+1)+u)^7+1) := by
  intro h
  have hmem : u ∈ List.range' 1 4 := List.mem_range'.mpr ⟨u-1, by omega, by omega⟩
  have hs := List.all_eq_true.mp slopes u hmem
  have hj : n / 128 < slopeBound u / 128 + 1 := by omega
  have hc := List.all_eq_true.mp hs (n/128) (List.mem_range.mpr hj)
  have hi : n % 128 < 128 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp hc (n%128) (List.mem_range.mpr hi)
  have he : 128*(n/128)+n%128 = n := by omega
  simp [he, Nat.not_le.mpr hn, Nat.dvd_iff_mod_eq_zero.mp h] at hh

private theorem seven_torsion {G : Type*} [CommGroup G] [Finite G] {u v : G}
    (hu : orderOf u = 7) (hv : v^7 = 1) (hind : v ∉ Subgroup.zpowers u) :
    49 ∣ Nat.card G := by
  let H := Subgroup.zpowers u
  let y : G ⧸ H := QuotientGroup.mk v
  have hy : y^7 = 1 := by simpa [y, ← QuotientGroup.mk_pow] using congrArg (QuotientGroup.mk (s := H)) hv
  have hne : y ≠ 1 := fun h => hind ((QuotientGroup.eq_one_iff v).mp h)
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hy7 := orderOf_eq_prime hy hne
  have hdiv : 7 ∣ Nat.card (G ⧸ H) := hy7 ▸ orderOf_dvd_natCard y
  have hcard : Nat.card H = 7 := (Nat.card_zpowers u).trans hu
  rw [H.card_eq_card_quotient_mul_card_subgroup, hcard]
  exact Nat.mul_dvd_mul hdiv (dvd_refl 7)

private def rootUnit {R : Type*} [CommRing R] (x : R) (h : x^7 = 1) : Rˣ :=
  ⟨x, x^6, by convert h using 1; ring, by convert h using 1; ring⟩

/-- Any counterexample would require two independent seventh roots of unity
modulo n⁷+1, so 49 divides the order of its unit group. -/
theorem totient_obstruction {n m : ℕ} (hn : 1 < n) (hlo : n < m)
    (hhi : m < n^3) (hd : n^7+1 ∣ m^7+1) : 49 ∣ (n^7+1).totient := by
  let M := n^7+1
  let R := ZMod M
  have h1 : 1 ≤ n := by omega
  have h36 : n^3 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h67 : 2*n^6 ≤ n^7 := by
    calc _ ≤ n*n^6 := Nat.mul_le_mul_right _ hn
         _ = n^7 := by ring
  have hc (a : ℕ) (ha : M ∣ a^7+1) : (-(a : R))^7 = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    push_cast at hz
    change (-(a : ZMod M))^7 = 1
    linear_combination -hz
  let u := rootUnit (-(n:R)) (hc n (dvd_refl M))
  let v := rootUnit (-(m:R)) (hc m hd)
  have hu : u^7 = 1 := Units.ext (by simpa [u, rootUnit] using hc n (dvd_refl M))
  have hv : v^7 = 1 := Units.ext (by simpa [v, rootUnit] using hc m hd)
  have hne : u ≠ 1 := by
    intro he
    have e := congrArg Units.val he
    change -(n:R) = 1 at e
    have hz : M ∣ n+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -e)
    have h16 : n ≤ n^6 := by simpa using (Nat.pow_le_pow_right h1 (by decide : 1 ≤ 6))
    have h1m := Nat.le_of_dvd (Nat.succ_pos n) hz
    dsimp [M] at h1m
    omega
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu7 : orderOf u = 7 := orderOf_eq_prime hu hne
  have noEven (i : ℕ) (hi : i ≤ 6) (e : (m:R)+(n:R)^i=0) : False := by
    have hz : M ∣ m+n^i := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact e)
    have := Nat.le_of_dvd (show 0 < m+n^i by omega) hz
    have := Nat.pow_le_pow_right h1 hi
    dsimp [M] at *
    omega
  have oddEq (i : ℕ) (hi : i ≤ 6) (e : (m:R)=(n:R)^i) : m = n^i := by
    have hz : (m : ZMod M) = ((n^i : ℕ) : ZMod M) := by push_cast; exact e
    have := Nat.pow_le_pow_right h1 hi
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz).eq_of_lt_of_lt
      (by dsimp [M]; omega) (by dsimp [M]; omega)
  have hnot : v ∉ Subgroup.zpowers u := by
    intro h
    classical
    obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
    rw [Finset.mem_range, hu7] at hi
    have he := congrArg Units.val hei
    change (-(n:R))^i = -(m:R) at he
    have h35 : n^3 ≤ n^5 := Nat.pow_le_pow_right h1 (by decide)
    interval_cases i
    · apply noEven 0 (by decide); linear_combination he
    · have := oddEq 1 (by decide) (by linear_combination he); simp at this; omega
    · apply noEven 2 (by decide); linear_combination he
    · have := oddEq 3 (by decide) (by linear_combination he); omega
    · apply noEven 4 (by decide); linear_combination he
    · have := oddEq 5 (by decide) (by linear_combination he); omega
    · apply noEven 6 (by decide); linear_combination he
  simpa only [R, M, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using seven_torsion hu7 hv hnot

/-- Modulo n+1, a sufficiently small signed offset from a multiple of n+1
can only be -1. This statement is uniform over all the multiples. -/
theorem small_offset {n m : ℕ} {t r : ℤ} (hd : n^7+1 ∣ m^7+1)
    (hoff : (m:ℤ) = t*(n+1)+r) (hsmall : |r^7+1| < (n:ℤ)+1) : r = -1 := by
  have hlinear : (n:ℤ)+1 ∣ (n:ℤ)^7+1 := by
    simpa using (show Odd 7 by decide).add_dvd_pow_add_pow (n : ℤ) 1
  have hz : (n:ℤ)+1 ∣ (m:ℤ)^7+1 := hlinear.trans (by exact_mod_cast hd)
  have hmr : (m:ℤ) ≡ r [ZMOD (n:ℤ)+1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-t, by linear_combination -hoff⟩
  have hzero := (hmr.pow 7).add_right 1
  have hr : (n:ℤ)+1 ∣ r^7+1 :=
    Int.modEq_zero_iff_dvd.mp (hzero.symm.trans (Int.modEq_zero_iff_dvd.mpr hz))
  have heq := Int.eq_zero_of_abs_lt_dvd hr hsmall
  apply (show StrictMono (fun x : ℤ => x^7) from (show Odd 7 by decide).strictMono_pow).injective
  change r^7 = (-1:ℤ)^7
  norm_num
  omega

/-- Mathar's conjecture on the finite range. -/
theorem cube_of_le_fifty {n : ℕ} (hn : 1 < n) (hbound : n ≤ 50) :
    sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3 :=
  cube_of_gap hn (fun _ hlo hhi => finite_gap hbound hlo hhi)

/-- The full conjectured equality holds when the totient fails the necessary
divisibility condition for an interior candidate. -/
theorem cube_of_totient {n : ℕ} (hn : 1 < n) (h : ¬ 49 ∣ (n^7+1).totient) :
    sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3 :=
  cube_of_gap hn (fun _ hlo hhi hd => h (totient_obstruction hn hlo hhi hd))

/-- Throughout the open interval the first four nontrivial lifts of -1
modulo n+1 (m+1 = t(n+1), t = 2, 3, 4, 5) are all excluded. -/
theorem no_small_linear_lift {n u : ℕ} (hu : 1 ≤ u) (hu' : u ≤ 4)
    (hlo : n < n*(u+1)+u) (hhi : n*(u+1)+u < n^3) :
    ¬ (n^7+1 ∣ (n*(u+1)+u)^7+1) := by
  by_cases hn : n ≤ 50
  · exact finite_gap hn hlo hhi
  · intro hd
    have hb := linear_gap hu hd
    exact slope_search hu hu' (by omega) (by unfold slopeBound; omega) hd

end A066023
