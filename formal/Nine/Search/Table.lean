import Nine.Search.Bits
import Mathlib.Data.List.Perm.Basic

/-! Natural numbers as bit sets and as short, packed tables of bit sets. -/

namespace Nine.Search

theorem bitsFor_spec {n i : ℕ} {f : ℕ → Bool} :
    (bitsFor f n).testBit i = true ↔ i < n ∧ f i = true := by
  induction n with
  | zero => simp [bitsFor]
  | succ n ih =>
    rw [bitsFor]
    split
    · next h =>
      change (bitsFor f n ||| (1 <<< n)).testBit i = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      rcases lt_trichotomy i n with hi | hi | hi
      · simp [hi,hi.ne',Nat.lt_succ_of_lt hi]
      · simp [hi,h]
      · simp [not_lt.mpr hi.le,hi.ne,not_lt.mpr (Nat.succ_le_of_lt hi)]
    · next h =>
      rw [ih]
      constructor
      · exact fun ⟨hi,hf⟩ => ⟨Nat.lt_succ_of_lt hi,hf⟩
      rintro ⟨hi,hf⟩
      exact ⟨lt_of_le_of_ne (Nat.le_of_lt_succ hi) (by rintro rfl; contradiction),hf⟩

theorem pack_spec {w n i j : ℕ} {f : ℕ → ℕ → Bool} (hj : j < w) :
    (pack w f n).testBit (i*w+j) = true ↔ i < n ∧ f i j = true := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    change ((pack w f n) ||| (bitsFor (f n) w <<< (n*w))).testBit (i*w+j) = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, bitsFor_spec]
    rcases lt_trichotomy i n with hi|hi|hi
    · have hl : i*w+j < n*w := by
        have := Nat.mul_le_mul_right w hi
        rw [Nat.succ_mul] at this
        omega
      simp [hi, Nat.lt_succ_of_lt hi, not_le.mpr hl]
    · simp [hi,hj]
    · have hl : w ≤ i*w+j-n*w := by
        have := Nat.mul_le_mul_right w hi
        rw [Nat.succ_mul] at this
        omega
      simp [not_lt.mpr hl, not_lt.mpr hi.le, not_lt.mpr (Nat.succ_le_of_lt hi)]

theorem slot_spec {w i j : ℕ} {f : ℕ → ℕ → Bool} (hi : i < w) :
    (slot w (pack w f w) i).testBit j = true ↔ j < w ∧ f i j = true := by
  change (((pack w f w) >>> (i*w)) &&& ((1 <<< w) - 1)).testBit j = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  by_cases hj : j < w
  · rw [pack_spec hj]
    simp [hi,hj]
  · simp [hj]

theorem dropBit_keeps {a i j : ℕ} (h : a.testBit j = true) (hne : i ≠ j) :
    (dropBit a i).testBit j = true := by
  apply eraseBits_keeps h
  change (1 <<< i).testBit j = false
  simp [Nat.shiftLeft_eq,hne]

def InMask (r : List ℕ) (a : ℕ) := ∀ j ∈ r, a.testBit j = true

theorem choices_sound {fuel allowed viable : ℕ} {check : ℕ → ℕ → Bool} {r : List ℕ}
    (h : choices fuel allowed viable check = true) (ha : InMask r allowed)
    (hv : ∃ j ∈ r, viable.testBit j = true) :
    ∃ i ∈ r, ∃ a, InMask r a ∧ check i a = true := by
  induction fuel generalizing allowed viable with
  | zero =>
    simp only [choices, beq_iff_eq] at h
    simp [h] at hv
  | succ fuel ih =>
    rw [choices] at h
    split at h
    · next he => simp only [beq_iff_eq] at he; simp [he] at hv
    rw [Bool.and_eq_true] at h
    by_cases hi : viable.log2 ∈ r
    · exact ⟨_,hi,allowed,ha,h.1⟩
    apply ih h.2
    · exact fun j hj => dropBit_keeps (ha j hj) (by rintro e; exact hi (e.symm ▸ hj))
    obtain ⟨j,hj,hbit⟩ := hv
    exact ⟨j,hj,dropBit_keeps hbit (by rintro e; exact hi (e.symm ▸ hj))⟩

end Nine.Search
