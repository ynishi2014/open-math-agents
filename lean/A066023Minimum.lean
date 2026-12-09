import Mathlib

namespace A066023

/-- The minimum in the original definition is the cube whenever the open interval
(n,n³) contains no admissible m. -/
theorem cube_of_gap {n : ℕ} (hn : 1 < n)
    (gap : ∀ m, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1) :
    sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3 := by
  let S := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}
  have hpow : 1 < n^7 := one_lt_pow₀ hn (by decide)
  have hadm : n^3 ∈ S := by
    refine ⟨n^7*(n^7-1)+1, by have := Nat.mul_pos (by omega : 0<n^7)
                                  (by omega : 0<n^7-1); omega, ?_⟩
    zify [show 1 ≤ n^7 by omega]
    ring
  change sInf S = n^3
  apply le_antisymm (Nat.sInf_le hadm)
  obtain ⟨k,hk,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hadm⟩)
  have hlt : n < sInf S := by
    by_contra! hle
    have hp := Nat.pow_le_pow_left hle 7
    have hmul : n^7+1 < k*(n^7+1) := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
    omega
  by_contra! hsm
  exact (gap _ hlt hsm) ⟨k, by simpa [Nat.mul_comm] using he⟩

end A066023
