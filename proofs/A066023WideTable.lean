import A066023WideReduction

namespace A066023.Parametric
open Polynomial IsUltrametricDist
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "L" => PadicAlgCl 7

open scoped Classical IntermediateField
local notation "F" => ZMod 7


def widePair (b k : ℕ) : Prop :=
  (b = 2 ∧ k = 1) ∨ (b = 3 ∧ (k = 1 ∨ k = 2)) ∨ (b = 6 ∧ (k = 1 ∨ k = 5))

theorem wide_mod {b : ℕ} {a : F} (ab : a^b = 1) (n : ℕ) : a^(n%b) = a^n := by
  conv_rhs => rw [←Nat.mod_add_div n b,pow_add,pow_mul,ab,one_pow,mul_one]

theorem wide_char_table {b k : ℕ} (hb : b = 2 ∨ b = 3 ∨ b = 6) (hk : 6*k ≤ 5*b)
    (n : ℤ) (wt : (diskIndex (wideGenerator b)^n)^(b+k) = diskIndex (wideGenerator b)) :
    widePair b k ∧ ∀ i : ℕ, (diskIndex (wideGenerator b)^n)^i = diskIndex (wideGenerator b) →
      i % b = k := by
  let a := diskIndex (wideGenerator b)^n
  have an : a^b = 1 := by
    have ord : diskIndex (wideGenerator b)^b = 1 := by
      rcases hb with rfl|rfl|rfl <;> decide
    unfold a
    rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,ord,one_zpow]
  change a^(b+k) = _ at wt
  rw [pow_add,an,one_mul] at wt
  have test : ∀ t : Fin 7, ∀ w : Fin 7, ∀ p : Fin 6,
      let y : F := w.val
      (t.val = 2 ∨ t.val = 3 ∨ t.val = 6) → y^t.val = 1 →
      p.val < t.val → y^p.val = diskIndex (wideGenerator t.val) →
      widePair t.val p.val ∧ ∀ j : Fin 6, j.val < t.val →
        y^j.val = diskIndex (wideGenerator t.val) → j.val = p.val := by
    unfold widePair
    decide +kernel
  have bound : b ≤ 6 := by omega
  obtain ⟨eq,one⟩ := test ⟨b,by omega⟩ ⟨a.val,a.val_lt⟩ ⟨k,by omega⟩ hb (by simpa using an) (by simp; omega) (by simpa using wt)
  refine ⟨eq,fun i hi => ?_⟩
  have le := Nat.mod_lt i (by omega : 0 < b)
  exact one ⟨i%b,by omega⟩ le (by simpa using ((wide_mod an i).trans hi))

def wideInitial (b k i : ℕ) : F :=
  if i = k then 1
  else if b = 3 ∧ k = 2 ∧ i = 11 then 6
  else if b = 6 ∧ k = 1 ∧ i = 13 then 6
  else if b = 6 ∧ k = 1 ∧ i = 19 then 4
  else if b = 6 ∧ k = 1 ∧ i = 25 then 5
  else if b = 6 ∧ k = 1 ∧ i = 31 then 2
  else 0

def wideRow (b k i : ℕ) : F :=
  if 0 < b ∧ 7*(b+k) ≤ i then
    let r := i - 7*(b+k)
    wideRow b k (7*k+r) + wideRow b k (b+k+r) - wideRow b k (k+r)
  else wideInitial b k i
termination_by i
decreasing_by all_goals omega

theorem wide_recurrence {b k : ℕ} (pos : 0 < b) (r : ℕ) :
    wideRow b k (7*(b+k)+r)-wideRow b k (7*k+r) =
      wideRow b k (b+k+r)-wideRow b k (k+r) := by
  rw [wideRow,if_pos (by omega),Nat.add_sub_cancel_left]
  ring

def wideAux (b k : ℕ) : ℕ → ℕ → F
  | 0, _ => 0
  | fuel+1, i =>
    if 0 < b ∧ 7*(b+k) ≤ i then
      let r := i - 7*(b+k)
      wideAux b k fuel (7*k+r) + wideAux b k fuel (b+k+r) - wideAux b k fuel (k+r)
    else wideInitial b k i

theorem wide_aux (b k n i : ℕ) (lim : i < n*(6*b)) : wideAux b k n i = wideRow b k i := by
  induction n generalizing i with
  | zero => simp at lim
  | succ n ih =>
    rw [Nat.succ_mul] at lim
    rw [wideAux,wideRow]
    split
    · dsimp only
      rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    · rfl

def wideCheck (b k : ℕ) : Bool :=
  (List.range (32*b/6+1)).all fun i =>
    i%b != k || wideAux b k 7 (7*i) - wideAux b k 7 i == -1

set_option maxHeartbeats 4000000 in
theorem wide_check {b k : ℕ} (pair : widePair b k) : wideCheck b k = true := by
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> decide +kernel


end
end A066023.Parametric
