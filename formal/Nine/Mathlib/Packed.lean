import Nine.Compute.Fields

/-! Correctness of the packed row operations, using only Lean core. -/

namespace Nine.Packed

variable {w n a b z i j : Nat}

theorem mask_eq (w : Nat) : mask w = 2 ^ w - 1 := by
  simp [mask, Nat.shiftLeft_eq]

theorem mask_lt (w : Nat) : mask w < 2 ^ w := by
  rw [mask_eq]
  have := Nat.two_pow_pos w
  omega

theorem and_mask_eq_mod (z w : Nat) : z &&& mask w = z % 2 ^ w := by
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod]

theorem digit_eq (w z i : Nat) :
    digit w z i = z / 2 ^ (w * i) % 2 ^ w := by
  rw [digit, and_mask_eq_mod, Nat.shiftRight_eq_div_pow]

theorem digit_lt (w z i : Nat) : digit w z i < 2 ^ w :=
  Nat.lt_of_le_of_lt Nat.and_le_right (mask_lt w)

theorem testBit_digit (hj : j < w) :
    (digit w z i).testBit j = z.testBit (w * i + j) := by
  simp [digit, mask_eq, Nat.testBit_shiftRight, hj]

theorem digit_and (w a b i : Nat) :
    digit w (a &&& b) i = digit w a i &&& digit w b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · simp only [Nat.testBit_and, testBit_digit hj]
  · simp [digit, mask_eq, hj]

theorem digit_or (w a b i : Nat) :
    digit w (a ||| b) i = digit w a i ||| digit w b i := by
  unfold digit
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

private theorem mask_succ (w n : Nat) :
    mask (w * (n + 1)) = mask w + 2 ^ w * mask (w * n) := by
  simp only [mask_eq, Nat.mul_succ, Nat.pow_add, Nat.mul_sub]
  rw [Nat.mul_comm (2 ^ (w*n)) (2 ^ w)]
  have h := Nat.two_pow_pos w
  have hl : 2 ^ w ≤ 2 ^ w * 2 ^ (w*n) := by
    simpa using Nat.mul_le_mul_left (2 ^ w) (Nat.two_pow_pos (w*n))
  omega

/-- The quotient defining the repeated low bit is exact. -/
theorem mask_mul_ones (hw : 1 ≤ w) (n : Nat) :
    mask w * ones w n = mask (w * n) := by
  have hm : 0 < mask w := by
    rw [mask_eq]
    have := Nat.one_lt_two_pow (show w ≠ 0 by omega)
    omega
  induction n with
  | zero => simp [ones, mask_eq]
  | succ n ih =>
    have he : mask (w * (n+1)) = mask w * (1 + 2 ^ w * ones w n) := by
      rw [mask_succ, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm (mask w) (2 ^ w), ih]
    rw [ones, he, Nat.mul_div_cancel_left _ hm]

theorem ones_succ (hw : 1 ≤ w) (n : Nat) :
    ones w (n+1) = 1 + 2 ^ w * ones w n := by
  have hm : 0 < mask w := by
    rw [mask_eq]
    have := Nat.one_lt_two_pow (show w ≠ 0 by omega)
    omega
  apply Nat.eq_of_mul_eq_mul_left hm
  rw [mask_mul_ones hw, mask_succ, Nat.mul_add, Nat.mul_one,
    Nat.mul_left_comm (mask w) (2 ^ w), mask_mul_ones hw]

private theorem mul_ones_succ (hw : 1 ≤ w) (a n : Nat) :
    a * ones w (n+1) = a + 2 ^ w * (a * ones w n) := by
  rw [ones_succ hw, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm a (2 ^ w)]

theorem digit_zero (w z : Nat) : digit w z 0 = z % 2 ^ w := by
  simp [digit_eq]

theorem digit_succ (w z i : Nat) :
    digit w z (i+1) = digit w (z / 2 ^ w) i := by
  rw [digit_eq, digit_eq, Nat.mul_succ, Nat.add_comm (w * i), Nat.pow_add,
    Nat.div_div_eq_div_mul]

private theorem div_cons (ha : a < 2 ^ w) (b : Nat) :
    (a + 2 ^ w * b) / 2 ^ w = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem digit_mul_ones (hw : 1 ≤ w) (ha : a < 2 ^ w) (hi : i < n) :
    digit w (a * ones w n) i = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [mul_ones_succ hw]
    cases i with
    | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ i => rw [digit_succ, div_cons ha, ih (by omega : i < n)]

theorem digit_broadcast (hw : 1 ≤ w) (hi : i < n) :
    digit w (broadcast w n z) i = z &&& mask w :=
  digit_mul_ones hw (Nat.lt_of_le_of_lt Nat.and_le_right (mask_lt w)) hi

theorem mul_ones_lt (hw : 1 ≤ w) (ha : a < 2 ^ w) (n : Nat) :
    a * ones w n < 2 ^ (w*n) := by
  apply Nat.lt_of_le_of_lt _ (mask_lt (w*n))
  rw [← mask_mul_ones hw]
  apply Nat.mul_le_mul_right
  rw [mask_eq]
  omega

theorem broadcast_lt (hw : 1 ≤ w) (n z : Nat) : broadcast w n z < 2 ^ (w*n) :=
  mul_ones_lt hw (Nat.lt_of_le_of_lt Nat.and_le_right (mask_lt w)) n

theorem digit_and_broadcast (hw : 1 ≤ w) (hi : i < n) :
    digit w (z &&& broadcast w n a) i = digit w z i &&& a := by
  rw [digit_and, digit_broadcast hw hi, Nat.and_comm a (mask w),
    ← Nat.and_assoc, mask_eq, Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt w z i)]

theorem digit_of_lt (hz : z < 2 ^ (w * i)) : digit w z i = 0 := by
  rw [digit, Nat.shiftRight_eq_zero z (w * i) hz, Nat.zero_and]

theorem digit_broadcast_of_le (hw : 1 ≤ w) (hi : n ≤ i) :
    digit w (broadcast w n z) i = 0 := by
  apply digit_of_lt
  exact Nat.lt_of_lt_of_le (broadcast_lt hw n z)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hi))

theorem digit_shiftLeft_of_lt (hi : i < n) :
    digit w (z <<< (w*n)) i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · have hn : w*i + j < w*n :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left w hi)
    rw [testBit_digit hj, Nat.testBit_shiftLeft]
    simp [Nat.not_le_of_gt hn]
  · simp [digit, mask_eq, hj]

theorem digit_shiftLeft_add (w n z j : Nat) :
    digit w (z <<< (w*n)) (n+j) = digit w z j := by
  rw [digit, Nat.mul_add, Nat.shiftRight_add, Nat.shiftLeft_shiftRight, digit]

/-- Rows in the lower block choose a, and rows in the upper block choose b. -/
theorem digit_duplicate (hw : 1 ≤ w) (hi : i < 2*n) :
    digit w (duplicate w n a b z) i =
      digit w z (i%n) &&& (if i<n then a else b) := by
  rw [duplicate, digit_or]
  by_cases h : i < n
  · rw [digit_shiftLeft_of_lt h, Nat.or_zero, digit_and_broadcast hw h,
      Nat.mod_eq_of_lt h, ite_eq_left h]
  · have hn : n ≤ i := by omega
    have hb : i - n < n := by omega
    have hm : i % n = i - n := by
      rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt hb]
    rw [digit_and, digit_broadcast_of_le hw hn, Nat.and_zero, Nat.zero_or, hm,
      ite_eq_right h, ← Nat.add_sub_of_le hn, digit_shiftLeft_add,
      digit_and_broadcast hw hb]
    rw [Nat.add_sub_cancel_left]

/-- Each subtrahend field fits under the corresponding copied digit, so
subtraction leaves no borrow for the next field. -/
private theorem digit_sub_mul_ones (hw : 1 ≤ w) (ha : a < 2 ^ w)
    (hz : z ≤ a * ones w n) (hfield : ∀ j < n, digit w z j ≤ a)
    (hi : i < n) :
    digit w (a * ones w n - z) i = a - digit w z i := by
  induction n generalizing z i with
  | zero => omega
  | succ n ih =>
    have hr : z % 2 ^ w ≤ a := by
      rw [← digit_zero]
      exact hfield 0 (Nat.zero_lt_succ _)
    have hq := Nat.div_le_div_right (c := 2 ^ w) hz
    rw [mul_ones_succ hw, div_cons ha] at hq
    have hsplit : a * ones w (n+1) - z =
        (a - z % 2 ^ w) + 2 ^ w * (a * ones w n - z / 2 ^ w) := by
      rw [mul_ones_succ hw, Nat.mul_sub]
      have ht := Nat.mul_le_mul_left (2 ^ w) hq
      have := Nat.mod_add_div z (2 ^ w)
      omega
    rw [hsplit]
    have hc : a - z % 2 ^ w < 2 ^ w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
    cases i with
    | zero =>
      rw [digit_zero, digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    | succ i =>
      rw [digit_succ, div_cons hc, digit_succ]
      apply ih hq _ (by omega)
      intro j hj
      rw [← digit_succ]
      exact hfield (j+1) (by omega)

theorem top_eq (w n : Nat) : top w n = 2 ^ (w - 1) * ones w n := by
  rw [top, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem guard_lt (hw : 1 ≤ w) : 2 ^ (w-1) < 2 ^ w :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem digit_top (hw : 1 ≤ w) (hi : i < n) :
    digit w (top w n) i = 2 ^ (w-1) := by
  rw [top_eq, digit_mul_ones hw (guard_lt hw) hi]

private theorem digit_guard_sub (hw : 1 ≤ w) (hi : i < n) :
    digit w (top w n - (z &&& (mask (w-1) * ones w n))) i =
      2 ^ (w-1) - (digit w z i &&& mask (w-1)) := by
  have hm := mask_lt (w-1)
  have hl := Nat.lt_trans hm (guard_lt hw)
  rw [top_eq, digit_sub_mul_ones hw (guard_lt hw) _ _ hi]
  · rw [digit_and, digit_mul_ones hw hl hi]
  · exact Nat.le_trans Nat.and_le_right (Nat.mul_le_mul_right _ (Nat.le_of_lt hm))
  · intro j hj
    rw [digit_and, digit_mul_ones hw hl hj]
    exact Nat.le_trans Nat.and_le_right (Nat.le_of_lt hm)

/-- All bits except the guard are zero in each result field. -/
theorem digit_zeros (hw : 1 ≤ w) (hi : i < n) :
    digit w (zeros w n z) i =
      if digit w z i &&& mask (w-1) = 0 then 2 ^ (w-1) else 0 := by
  unfold zeros
  dsimp only
  rw [digit_and, digit_guard_sub hw hi, digit_top hw hi]
  by_cases h : digit w z i &&& mask (w-1) = 0
  · simp [h, Nat.and_self]
  · have hlt : 2 ^ (w-1) - (digit w z i &&& mask (w-1)) < 2 ^ (w-1) := by
      have := Nat.two_pow_pos (w-1)
      omega
    rw [ite_eq_right h]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : w-1 = j
    · subst j
      simp [Nat.testBit_lt_two_pow hlt]
    · simp [hj]

/-- The guard bit of each input row is ignored before testing for zero. -/
theorem testBit_zeros_iff (hw : 1 ≤ w) (hi : i < n) :
    (zeros w n z).testBit (w*i + (w-1)) = true ↔ digit w z i &&& mask (w-1) = 0 := by
  rw [← testBit_digit (show w-1 < w by omega), digit_zeros hw hi]
  split <;> simp_all [Nat.testBit_two_pow_self]

theorem testBit_zeros (hw : 1 ≤ w) (hi : i < n) (hz : digit w z i = 0) :
    (zeros w n z).testBit (w*i + (w-1)) = true := by
  rw [testBit_zeros_iff hw hi, hz, Nat.zero_and]

theorem zeros_lt (hw : 1 ≤ w) (n z : Nat) : zeros w n z < 2 ^ (w*n) := by
  have ht : top w n < 2 ^ (w*n) := by
    rw [top_eq]
    exact mul_ones_lt hw (guard_lt hw) n
  exact Nat.lt_of_le_of_lt Nat.and_le_right ht

theorem eq_zero_of_digits (hw : 1 ≤ w) (hz : z < 2 ^ (w*n))
    (hd : ∀ i < n, digit w z i = 0) : z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < w*n
  · have hi : k/w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])
    have hb := testBit_digit (z := z) (i := k/w) (Nat.mod_lt k hw)
    rw [hd _ hi, Nat.add_comm, Nat.mod_add_div] at hb
    simpa using hb.symm
  · have ht : z < 2 ^ k := Nat.lt_of_lt_of_le hz
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))
    simp [Nat.testBit_lt_two_pow ht]

theorem zeros_eq_zero_iff (hw : 1 ≤ w) :
    zeros w n z = 0 ↔ ∀ i < n, digit w z i &&& mask (w-1) ≠ 0 := by
  constructor
  · intro hz i hi hempty
    have hb := (testBit_zeros_iff hw hi).mpr hempty
    simp [hz] at hb
  · intro hall
    apply eq_zero_of_digits hw (zeros_lt hw n z)
    intro i hi
    rw [digit_zeros hw hi, ite_eq_right (hall i hi)]

theorem digit_ne_zero_of_zeros_eq_zero (hw : 1 ≤ w) (hi : i < n)
    (hz : zeros w n z = 0) : digit w z i ≠ 0 := by
  intro he
  apply (zeros_eq_zero_iff hw).mp hz i hi
  rw [he, Nat.zero_and]

end Nine.Packed
