import A066023Totient

/-!
# A kernel checker for finite ranges in OEIS A066023

A Lucas certificate proves the primality of one divisor of Φ₁₄(n). For its
chosen power, there are only seven possible residues of m. The final check
enumerates lifts of those residues up to n³.
-/

namespace A066023.Finite

/-- Repeated squaring with a structural recursion bound. -/
def modPower (p a e : ℕ) : ℕ → ℕ
  | 0 => 1
  | f+1 =>
    if e=0 then 1 else
    let v := modPower p ((a*a)%p) (e/2) f
    if e%2=0 then v else v*a%p

private theorem modPower_spec (p : ℕ) (f a e : ℕ) (he : e < 2^f) :
    ((modPower p a e f:ℕ):ZMod p)=(a:ZMod p)^e := by
  induction f generalizing a e with
  | zero =>
    have h : e=0 := by simpa using he
    simp [h,modPower]
  | succ f ih =>
    by_cases eq : e=0
    · simp [modPower,eq]
    rw [modPower,if_neg eq]
    have he' : e/2 < 2^f := by rw [pow_succ] at he;omega
    have hstep := ih ((a*a)%p) (e/2) he'
    rw [ZMod.natCast_mod,Nat.cast_mul,←pow_two (a:ZMod p),←pow_mul] at hstep
    split
    next h => rw [hstep];congr 1;omega
    next h =>
      rw [ZMod.natCast_mod,Nat.cast_mul,hstep,←pow_succ]
      congr 1
      omega

structure PrimeNode where
  p : ℕ
  base : ℕ
  factors : List (ℕ × ℕ)
  deriving Inhabited

private def node (rows : Array PrimeNode) (i : ℕ) := rows.getD i default

private def oneTest (p a e : ℕ) : Bool := decide (((modPower p a e 128:ℕ):ZMod p)=1)

def checkPrime (rows : Array PrimeNode) (i : ℕ) : Bool :=
  let row := node rows i
  if row.p < 256 then decide row.p.Prime else
    decide (row.p < 2^128) &&
      (decide ((row.factors.map (fun z => (node rows z.1).p^z.2)).prod=row.p-1) &&
      (oneTest row.p row.base (row.p-1) &&
       row.factors.all (fun z => decide (z.1 < i) && !(oneTest row.p row.base ((row.p-1)/(node rows z.1).p)))))

private theorem prime_in_product {p : ℕ} (hp : p.Prime) (xs : List (ℕ × ℕ))
    (h : p ∣ (xs.map (fun z => z.1^z.2)).prod) : ∃ z∈xs, p∣z.1 := by
  induction xs with
  | nil => simp [hp.not_dvd_one] at h
  | cons a as ih =>
    rcases hp.dvd_mul.mp (by simpa using h : p∣a.1^a.2*(as.map (fun z => z.1^z.2)).prod) with ha|hs
    · exact ⟨a,by simp,hp.dvd_of_dvd_pow ha⟩
    · obtain ⟨z,hz,h⟩ := ih hs
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

theorem prime_sound (rows : Array PrimeNode)
    (h : ∀ i, i < rows.size → checkPrime rows i=true) (i : ℕ) (hi : i < rows.size) :
    (node rows i).p.Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let row := node rows i
    have hc := h i hi
    change (if row.p < 256 then _ else _) = true at hc
    split at hc
    next => exact of_decide_eq_true hc
    next hlarge =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨hbound,hprod,hfirst,hfs⟩ := hc
      change row.p < 2^128 at hbound
      change (row.factors.map (fun z => (node rows z.1).p^z.2)).prod = row.p-1 at hprod
      have size : row.p-1 < 2^128 := by omega
      apply lucas_primality _ (row.base:ZMod row.p)
      · rw [←modPower_spec _ _ _ _ size];exact of_decide_eq_true hfirst
      · intro q hq hdiv
        let xs := row.factors.map (fun z => ((node rows z.1).p,z.2))
        have hx : q ∣ (xs.map (fun z => z.1^z.2)).prod := by
          rw [←hprod] at hdiv
          simpa [xs,List.map_map,Function.comp_def] using hdiv
        obtain ⟨z,hz,hqz⟩ := prime_in_product hq xs hx
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
        have hr := List.all_eq_true.mp hfs f hf
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hr
        have hpr := ih f.1 hr.1 (hr.1.trans hi)
        have eq := (Nat.prime_dvd_prime_iff_eq hq hpr).mp hqz
        subst q
        have hb := (Nat.div_le_self (row.p-1) (node rows f.1).p).trans_lt size
        rw [←modPower_spec _ _ _ _ hb]
        exact of_decide_eq_false hr.2

def rootResidue (n q j : ℕ) := (((-(-(n:ℤ))^j) % (q:ℤ)).toNat)

def rowOK (rows : Array PrimeNode) (n : ℕ) (ref : ℕ × ℕ) : Bool :=
  let q := (node rows ref.1).p^ref.2
  decide (ref.1 < rows.size) &&
    (decide (q∣cycloValue n) &&
     (List.range 7).all (fun j => (List.range (n^3/q+1)).all (fun b =>
       let m := rootResidue n q j + q*b
       decide (m ≤ n) || decide (n^3 ≤ m) || (m^7+1)%(n^7+1) != 0)))

private theorem raw_id (x : ℤ) (j : Fin 7) : Branches.rawRoot x j= -(-x)^j.val := by
  fin_cases j <;> simp [Branches.rawRoot]

theorem row_sound (rows : Array PrimeNode) (n : ℕ) (ref : ℕ × ℕ)
    (hp : ∀ i, i < rows.size → checkPrime rows i=true) (hok : rowOK rows n ref=true)
    {m : ℕ} (hl : n < m) (hr : m < n^3) : ¬n^7+1∣m^7+1 := by
  intro hd
  let p := (node rows ref.1).p
  let q := p^ref.2
  unfold rowOK at hok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨hidx,hq,hrows⟩ := hok
  have hpr : p.Prime := prime_sound rows hp ref.1 hidx
  have hqpos : 0<q := pow_pos hpr.pos _
  have hΦ : (q:ℤ)∣Branches.phi n := by rw [←cycloValue_cast];exact_mod_cast hq
  have hN : cycloValue n∣n^7+1 := by rw [←split_cycloValue];exact dvd_mul_left _ _
  have hv : (q:ℤ)∣(m:ℤ)^7+1 := by exact_mod_cast hq.trans (hN.trans hd)
  obtain ⟨j,hj⟩ := Branches.raw_prime_power_branch (e:=ref.2) hpr (by exact_mod_cast hΦ) (by exact_mod_cast hv)
  rw [raw_id] at hj
  have he : -(-(n:ℤ))^j.val ≡ (m:ℤ) [ZMOD (q:ℤ)] :=
    Int.modEq_iff_dvd.mpr (by exact_mod_cast hj)
  have hrem : rootResidue n q j.val = m%q := by
    simpa only [rootResidue,Int.toNat_emod (Int.natCast_nonneg _) (Int.natCast_nonneg _),Int.toNat_natCast] using congrArg Int.toNat he
  have hqle : m/q < n^3/q+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hr.le)
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hrows _ (List.mem_range.mpr j.isLt))
    (m/q) (List.mem_range.mpr hqle)
  change (decide (rootResidue n q j.val+q*(m/q) ≤ n) || decide (n^3 ≤ rootResidue n q j.val+q*(m/q)) ||
    ((rootResidue n q j.val+q*(m/q))^7+1)%(n^7+1) != 0)=true at hrow
  simp [hrem,Nat.mod_add_div,not_le_of_gt hl,not_le_of_gt hr,Nat.dvd_iff_mod_eq_zero.mp hd] at hrow

/-- Aggregate independently checkable rows covering 2 through refs.size+1. -/
theorem table_gap (rows : Array PrimeNode) (refs : Array (ℕ × ℕ))
    (hp : (List.range rows.size).all (checkPrime rows)=true)
    (hr : (List.range refs.size).all (fun i => rowOK rows (i+2) (refs.getD i default))=true)
    {n m : ℕ} (hn : 2 ≤ n) (hN : n ≤ refs.size+1) (lo : n < m) (hi : m < n^3) :
    ¬n^7+1∣m^7+1 := by
  let i := n-2
  have ei : i+2=n := by dsimp [i];omega
  have hb : i < refs.size := by omega
  have hrow := List.all_eq_true.mp hr i (List.mem_range.mpr hb)
  rw [ei] at hrow
  exact row_sound rows n _ (fun j hj => List.all_eq_true.mp hp j (List.mem_range.mpr hj)) hrow lo hi


theorem choose_root {n m p e : ℕ} (hp : p.Prime) (hq : p^e∣cycloValue n)
    (hd : n^7+1∣m^7+1) : ∃ j : Fin 7, rootResidue n (p^e) j.val=m%(p^e) := by
  have hΦ : (p:ℤ)^e∣Branches.phi n := by rw [←cycloValue_cast];exact_mod_cast hq
  have hN : cycloValue n∣n^7+1 := by rw [←split_cycloValue];exact dvd_mul_left _ _
  have hv : (p:ℤ)^e∣(m:ℤ)^7+1 := by exact_mod_cast hq.trans (hN.trans hd)
  obtain ⟨j,hj⟩ := Branches.raw_prime_power_branch hp hΦ hv
  rw [raw_id] at hj
  have he : -(-(n:ℤ))^j.val ≡ (m:ℤ) [ZMOD ((p^e:ℕ):ℤ)] :=
    Int.modEq_iff_dvd.mpr (by exact_mod_cast hj)
  exact ⟨j,by simpa only [rootResidue,Int.toNat_emod (Int.natCast_nonneg _) (Int.natCast_nonneg _),
    Int.toNat_natCast] using congrArg Int.toNat he⟩

abbrev Ref := ℕ × ℕ

def checkPair (rows : Array PrimeNode) (n : ℕ) (r : Ref × Ref) : Bool :=
  if r.2.2=0 then rowOK rows n r.1 else
  let a := (node rows r.1.1).p^r.1.2
  let b := (node rows r.2.1).p^r.2.2
  decide (r.1.1 < rows.size) && (decide (r.2.1 < rows.size) &&
    (decide (a∣cycloValue n) && (decide (b∣cycloValue n) &&
    (if hc : a.Coprime b then
      (List.range 7).all fun j => (List.range 7).all fun k =>
        let base := (Nat.chineseRemainder hc (rootResidue n a j) (rootResidue n b k)).val
        (List.range (n^3/(a*b)+1)).all fun q =>
          let m := base+a*b*q
          decide (m ≤ n) || decide (n^3 ≤ m) || (m^7+1)%(n^7+1) != 0
     else false))))

theorem pair_sound (rows : Array PrimeNode) (n : ℕ) (r : Ref × Ref)
    (hp : ∀ i, i < rows.size → checkPrime rows i=true) (hok : checkPair rows n r=true)
    {m : ℕ} (hl : n < m) (hr : m < n^3) : ¬n^7+1∣m^7+1 := by
  by_cases e : r.2.2=0
  · exact row_sound rows n r.1 hp (by simpa [checkPair,e] using hok) hl hr
  intro hd
  simp only [checkPair,if_neg e,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨ia,ib,da,db,hrest⟩ := hok
  let a := (node rows r.1.1).p^r.1.2
  let b := (node rows r.2.1).p^r.2.2
  have pa := prime_sound rows hp r.1.1 ia
  have pb := prime_sound rows hp r.2.1 ib
  have a0 : a≠0 := pow_ne_zero _ pa.ne_zero
  have b0 : b≠0 := pow_ne_zero _ pb.ne_zero
  obtain ⟨j,ja⟩ := choose_root pa da hd
  obtain ⟨k,kb⟩ := choose_root pb db hd
  by_cases hc : a.Coprime b
  · rw [dif_pos hc] at hrest
    let base := (Nat.chineseRemainder hc (rootResidue n a j.val) (rootResidue n b k.val)).val
    have he1 : m ≡ rootResidue n a j.val [MOD a] := by rw [ja];exact (Nat.mod_modEq _ _).symm
    have he2 : m ≡ rootResidue n b k.val [MOD b] := by rw [kb];exact (Nat.mod_modEq _ _).symm
    have he : m%(a*b)=base%(a*b) := Nat.chineseRemainder_modEq_unique hc he1 he2
    have heq : base=m%(a*b) := by rwa [Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hc _ _ a0 b0),eq_comm] at he
    have checkj := List.all_eq_true.mp hrest j.val (List.mem_range.mpr j.isLt)
    have checkk := List.all_eq_true.mp checkj k.val (List.mem_range.mpr k.isLt)
    have hle : m/(a*b) < n^3/(a*b)+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hr.le)
    have test := List.all_eq_true.mp checkk (m/(a*b)) (List.mem_range.mpr hle)
    change (decide (base+a*b*(m/(a*b)) ≤ n) || decide (n^3 ≤ base+a*b*(m/(a*b))) ||
      ((base+a*b*(m/(a*b)))^7+1)%(n^7+1) != 0)=true at test
    simp [heq,Nat.mod_add_div,not_le_of_gt hl,not_le_of_gt hr,Nat.dvd_iff_mod_eq_zero.mp hd] at test
  · rw [dif_neg hc] at hrest
    contradiction

theorem table_pair_gap (rows : Array PrimeNode) (refs : Array (Ref × Ref))
    (hp : (List.range rows.size).all (checkPrime rows)=true)
    (hr : (List.range refs.size).all (fun i => checkPair rows (i+2) (refs.getD i default))=true)
    {n m : ℕ} (hn : 2 ≤ n) (hN : n ≤ refs.size+1) (lo : n < m) (hi : m < n^3) :
    ¬n^7+1∣m^7+1 := by
  let i := n-2
  have ei : i+2=n := by dsimp [i];omega
  have hb : i < refs.size := by omega
  have hrow := List.all_eq_true.mp hr i (List.mem_range.mpr hb)
  rw [ei] at hrow
  exact pair_sound rows n _ (fun j hj => List.all_eq_true.mp hp j (List.mem_range.mpr hj)) hrow lo hi
theorem interval_pair_gap (start : ℕ) (rows : Array PrimeNode) (refs : Array (Ref × Ref))
    (hp : (List.range rows.size).all (checkPrime rows)=true)
    (hr : (List.range refs.size).all (fun i => checkPair rows (i+start) (refs.getD i default))=true)
    {n m : ℕ} (hn : start ≤ n) (hN : n < refs.size+start) (lo : n < m) (hi : m < n^3) :
    ¬n^7+1∣m^7+1 := by
  let i := n-start
  have ei : i+start=n := by dsimp [i];omega
  have hb : i < refs.size := by omega
  have hrow := List.all_eq_true.mp hr i (List.mem_range.mpr hb)
  rw [ei] at hrow
  exact pair_sound rows n _ (fun j hj => List.all_eq_true.mp hp j (List.mem_range.mpr hj)) hrow lo hi


end A066023.Finite
