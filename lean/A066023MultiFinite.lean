import A066023Pratt

namespace A066023.Finite

abbrev PrimeValue := {p : ℕ // p.Prime}

private def entry (rows : Array PrimeValue) (i : ℕ) : PrimeValue := rows.getD i ⟨2, Nat.prime_two⟩

/-- Test one CRT class after adjoining the supplied prime powers in order.
The least representative is a lower bound for every subsequent lift. -/
def checkClasses (rows : Array PrimeValue) (n : ℕ) : List Ref → ℕ → ℕ → Bool
  | [], M, v => (List.range (n^3/M+1)).all fun k =>
      let m := v+M*k
      decide (m ≤ n) || decide (n^3 ≤ m) || (m^7+1)%(n^7+1) != 0
  | r::rs, M, v =>
    let q := ((entry rows r.1).val)^r.2
    decide (r.1 < rows.size) && (decide (q ∣ cycloValue n) &&
      (if hc : M.Coprime q then
        (List.range 7).all fun j =>
          let b := (Nat.chineseRemainder hc v (rootResidue n q j)).val
          decide (n^3 ≤ b) || checkClasses rows n rs (M*q) b
       else false))

theorem classes_sound (rows : Array PrimeValue) (n : ℕ)
    {m : ℕ} (lo : n < m) (hi : m < n^3)
    (hd : n^7+1 ∣ m^7+1) (rs : List Ref) (M v : ℕ) (pos : M≠0) (cast : v=m%M) :
    checkClasses rows n rs M v ≠ true := by
  induction rs generalizing M v with
  | nil =>
    intro hok
    have km : m/M < n^3/M+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
    have test := List.all_eq_true.mp hok (m/M) (List.mem_range.mpr km)
    change (decide (v+M*(m/M) ≤ n) || decide (n^3 ≤ v+M*(m/M)) ||
      ((v+M*(m/M))^7+1)%(n^7+1) != 0)=true at test
    simp [cast,Nat.mod_add_div,not_le_of_gt lo,not_le_of_gt hi,Nat.dvd_iff_mod_eq_zero.mp hd] at test
  | cons r rs ih =>
    intro hok
    let q := ((entry rows r.1).val)^r.2
    simp only [checkClasses,Bool.and_eq_true,decide_eq_true_eq] at hok
    obtain ⟨idx,fac,h⟩ := hok
    have pr := (entry rows r.1).property
    obtain ⟨j,root⟩ := choose_root pr fac hd
    by_cases hc : M.Coprime q
    · rw [dif_pos hc] at h
      let b := (Nat.chineseRemainder hc v (rootResidue n q j.val)).val
      have h1 : m ≡ v [MOD M] := by rw [cast]; exact (Nat.mod_modEq _ _).symm
      have h2 : m ≡ rootResidue n q j.val [MOD q] := by rw [root]; exact (Nat.mod_modEq _ _).symm
      have eq : m%(M*q)=b%(M*q) := Nat.chineseRemainder_modEq_unique hc h1 h2
      have qpos : q≠0 := pow_ne_zero _ pr.ne_zero
      have bnd : b<M*q := Nat.chineseRemainder_lt_mul hc _ _ pos qpos
      rw [Nat.mod_eq_of_lt bnd] at eq
      have test := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
      change (decide (n^3 ≤ b) || checkClasses rows n rs (M*q) b)=true at test
      have small := (Nat.mod_le m (M*q)).trans_lt hi
      rw [eq] at small
      exact ih _ _ (mul_ne_zero pos qpos) eq.symm (by simpa [not_le_of_gt small] using test)
    · rw [dif_neg hc] at h
      contradiction

/-- A consecutive interval of cube inputs, including both prime and composite
cyclotomic factors. Each table entry chooses its own list of CRT moduli. -/
theorem interval_cube_gap (start : ℕ) (rows : Array PrimeValue) (refs : Array (List Ref))
    (hr : (List.range refs.size).all (fun i => checkClasses rows ((i+start)^3) (refs.getD i []) 1 0)=true)
    {s m : ℕ} (hs : start ≤ s) (he : s < refs.size+start) (lo : s^3 < m) (hi : m < (s^3)^3) :
    ¬(s^3)^7+1 ∣ m^7+1 := by
  intro hd
  let i := s-start
  have index : i < refs.size := by dsimp [i]; omega
  have input : i+start=s := by dsimp [i]; omega
  have row := List.all_eq_true.mp hr i (List.mem_range.mpr index)
  rw [input] at row
  exact classes_sound rows (s^3)
    lo hi hd _ 1 0 (by decide) (Nat.mod_one m).symm row

/-- Compose separately reduced pieces of a large certificate table. -/
def Slice (f : ℕ → Bool) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → f i=true

theorem slice_checked (f : ℕ → Bool) (start count : ℕ)
    (ok : (List.range count).all (fun i => f (start+i))=true) : Slice f start (start+count) := by
  intro i hlo hhi
  have z := List.all_eq_true.mp ok (i-start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hlo] using z

theorem slice_join {f : ℕ → Bool} {a b c : ℕ} (lo : Slice f a b) (hi : Slice f b c) : Slice f a c := by
  intro i lb ub
  by_cases h : i < b
  · exact lo i lb h
  · exact hi i (by omega) ub

theorem all_slice {f : ℕ → Bool} {n : ℕ} (h : Slice f 0 n) : (List.range n).all f=true := by
  apply List.all_eq_true.mpr
  intro i mem
  exact h i (Nat.zero_le _) (List.mem_range.mp mem)

end A066023.Finite
