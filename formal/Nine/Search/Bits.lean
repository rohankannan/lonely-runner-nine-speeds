import Nine.Compute.Program
import Mathlib.Data.Nat.Bitwise

/-!
Bit sets in ordinary natural numbers. An intentionally one-sided specification
is enough: a failed check or insufficient fuel never accepts a branch.
-/

namespace Nine.Search

theorem bitAll_sound {fuel bits : ℕ} {check : ℕ → Bool}
    (h : bitAll fuel bits check = true) (i : ℕ) (hi : bits.testBit i = true) :
    check i = true := by
  induction fuel generalizing bits with
  | zero =>
    simp only [bitAll, beq_iff_eq] at h
    simp [h] at hi
  | succ fuel ih =>
    rw [bitAll] at h
    split at h
    · next hb =>
        simp only [beq_iff_eq] at hb
        simp [hb] at hi
    · rw [Bool.and_eq_true] at h
      by_cases he : bits.log2 = i
      · exact he ▸ h.1
      · apply ih h.2
        change (bits ^^^ (1 <<< bits.log2)).testBit i = true
        simp [Nat.testBit_xor, Nat.shiftLeft_eq, hi, he]

theorem eraseBits_keeps {mask success i : ℕ} (h : mask.testBit i = true)
    (hs : success.testBit i = false) : (eraseBits mask success).testBit i = true := by
  change (mask ^^^ (mask &&& success)).testBit i = true
  simp [Nat.testBit_xor, Nat.testBit_and, h, hs]

theorem full_has {n i : ℕ} (h : i < n) : (full n).testBit i = true := by
  change ((1 <<< n) - 1).testBit i = true
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, h]

end Nine.Search
