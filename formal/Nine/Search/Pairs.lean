import Nine.Compute.Pairs
import Nine.Search.Cover
import Nine.Mathlib.Packed

open Nine.Packed
namespace Nine.Search
variable {w i j n z a b fuel times allowed live : Nat} {g : Matrix} {pick : Nat → Nat}

private theorem bitValue (x : Nat) : x &&& 1 = (x.testBit 0).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-- Sampling copy i of a width w−1 broadcast at position w*i extracts
bit i. The separately shifted bit supplies the last row, including w=1. -/
theorem pairSpread_digit (hi : i < w) :
    digit w (pairSpread w z) i = (z.testBit i).toNat := by
  let d := w - 1
  have hw : 1 ≤ w := by omega
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  change digit w ((broadcast d d z &&& ones w d) |||
    (((z >>> d) &&& 1) <<< (w*d))) i = _
  rw [digit_or, digit_and]
  by_cases h : i < d
  · have hon : digit w (ones w d) i = 1 := by
      simpa only [Nat.one_mul] using digit_mul_ones hw h1 h
    rw [hon, digit_shiftLeft_of_lt h, Nat.or_zero, bitValue]
    rw [testBit_digit (show 0 < w by omega), Nat.add_zero]
    have he : w * i = d * i + i := by
      rw [show w = d + 1 by omega, Nat.succ_mul]
    rw [he, ← testBit_digit h, digit_broadcast (by omega) h]
    simp [mask_eq, h]
  · have he : i = d := by omega
    subst i
    have hon : digit w (ones w d) d = 0 := by
      apply digit_of_lt
      simpa only [Nat.one_mul] using mul_ones_lt hw h1 d
    have hh : digit w (((z >>> d) &&& 1) <<< (w*d)) d = ((z >>> d) &&& 1) := by
      have e := digit_shiftLeft_add w d ((z >>> d) &&& 1) 0
      rwa [Nat.add_zero, digit_zero, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right h1)] at e
    rw [hon, Nat.and_zero, Nat.zero_or, hh, bitValue, Nat.testBit_shiftRight, Nat.add_zero]

/-- A product of a single fitting row by a word with only 0 or 1 in
each lane has no carries between those lanes. -/
private theorem digit_binary_mul (hb : b < 2 ^ w) (hz : ∀ k ≤ i, digit w z k ≤ 1) :
    digit w (z * b) i = digit w z i * b := by
  induction i generalizing z with
  | zero =>
    have hlo := hz 0 le_rfl
    rw [digit_zero] at hlo
    have hlt : z % 2 ^ w * b < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b hlo) (by simpa using hb)
    have he : z * b = z % 2 ^ w * b + 2 ^ w * (z / 2 ^ w * b) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
    rw [he, digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, digit_zero]
  | succ i ih =>
    have hlo := hz 0 (Nat.zero_le _)
    rw [digit_zero] at hlo
    have hlt : z % 2 ^ w * b < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b hlo) (by simpa using hb)
    have he : z * b = z % 2 ^ w * b + 2 ^ w * (z / 2 ^ w * b) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
    rw [he, digit_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt hlt, Nat.zero_add, digit_succ]
    apply ih
    intro k hk
    rw [← digit_succ]
    exact hz _ (Nat.succ_le_succ hk)

theorem pairBlock_bit (hi : i < w) (hj : j < w) :
    (pairBlock w a b).testBit (i*w+j) = (a.testBit i && b.testBit j) := by
  have hz (k : Nat) (hk : k ≤ i) : digit w (pairSpread w a) k ≤ 1 := by
    rw [pairSpread_digit (Nat.lt_of_le_of_lt hk hi)]
    cases a.testBit k <;> decide
  change (pairSpread w a * (b &&& mask w)).testBit _ = _
  rw [Nat.mul_comm i w, ← testBit_digit hj,
    digit_binary_mul (Nat.lt_of_le_of_lt Nat.and_le_right (mask_lt w)) hz,
    pairSpread_digit hi]
  cases a.testBit i <;> simp [mask_eq, hj]

theorem pairAt_eq (w : Nat) (g : Matrix) (j : Nat) :
    pairAt w g j = pairBlock w (g j) (g j) := by
  cases j <;> rfl

theorem MustHit.pairAt_false (hi : i < w) (hj : j < w)
    (h : MustHit g [i,j] times) (ht : times.testBit n = true) :
    (pairAt w g n).testBit (i*w+j) = false := by
  rw [pairAt_eq, pairBlock_bit hi hj]
  obtain ⟨x,hx,hb⟩ := h _ ht
  simp at hx
  rcases hx with rfl | rfl <;> simp [hb]

theorem MustHit.dropBit {r : List Nat} (h : MustHit g r times) (n : Nat) :
    MustHit g r (dropBit times n) := by
  intro t ht
  apply h
  change (times ^^^ (times &&& (1 <<< n))).testBit t = true at ht
  rw [Nat.testBit_xor, Nat.testBit_and] at ht
  cases he : times.testBit t
  · simp [he] at ht
  · rfl

private theorem beqIf (x y f t : Nat) :
    Bool.casesOn (motive := fun _ => Nat) (Nat.beq x y) f t =
      if x = y then t else f := by
  split
  · next h => rw [h, Nat.beq_refl]
  · next h =>
    have he : Nat.beq x y = false := by
      apply Bool.eq_false_iff.mpr
      exact fun hh => h (Nat.beq_eq.mp hh)
    rw [he]

theorem finalPairsFrom_zero (w : Nat) (g : Matrix) (pick : Nat → Nat)
    (times live : Nat) : finalPairsFrom w g pick 0 times live = live := rfl

/-- Specification of the optimized kernel recursion. A checked set bit
is cleared by XOR in the implementation. -/
theorem finalPairsFrom_succ (w : Nat) (g : Matrix) (pick : Nat → Nat)
    (n times live : Nat) :
    finalPairsFrom w g pick (n+1) times live =
    if live = 0 then 0 else
    if times = 0 then live else
    if times.testBit (pick times) then
      finalPairsFrom w g pick n (dropBit times (pick times))
        (eraseBits live (pairAt w g (pick times)))
    else live := by
  let j := pick times
  change Bool.casesOn (motive := fun _ => Nat) (Nat.beq live 0)
      (Bool.casesOn (motive := fun _ => Nat) (Nat.beq times 0)
        (Bool.casesOn (motive := fun _ => Nat) (Nat.beq ((times >>> j) &&& 1) 0)
          (finalPairsFrom w g pick n (times ^^^ (1 <<< j))
            (eraseBits live (pairAt w g j))) live) live) 0 = _
  rw [beqIf, beqIf, beqIf, bitValue, Nat.testBit_shiftRight, Nat.add_zero]
  cases hp : times.testBit j
  · simp [j] at hp ⊢
  · have hd : dropBit times j = times ^^^ (1 <<< j) := by
      change times ^^^ (times &&& (1 <<< j)) = _
      simp [Nat.shiftLeft_eq, Nat.and_two_pow, hp]
    simp [← hd, j] at hp ⊢

theorem finalPairsFrom_keeps (hi : i < w) (hj : j < w)
    (h : MustHit g [i,j] times) (hl : live.testBit (i*w+j) = true) :
    (finalPairsFrom w g pick fuel times live).testBit (i*w+j) = true := by
  induction fuel generalizing times live with
  | zero => exact hl
  | succ n ih =>
    rw [finalPairsFrom_succ]
    split
    · next he => exact he ▸ hl
    split
    · exact hl
    split
    · next ht => exact ih (h.dropBit _) (eraseBits_keeps hl (h.pairAt_false hi hj ht))
    · exact hl

theorem finalPairsFrom_ne_zero (hi : i < w) (hj : j < w)
    (h : MustHit g [i,j] times) (hl : live.testBit (i*w+j) = true) :
    finalPairsFrom w g pick fuel times live ≠ 0 := by
  intro he
  have hb := finalPairsFrom_keeps (pick := pick) (fuel := fuel) hi hj h hl
  simp [he] at hb

theorem finalPairs_ne_zero (hi : i < w) (hj : j < w)
    (h : MustHit g [i,j] times) : finalPairs w g pick fuel times ≠ 0 := by
  apply finalPairsFrom_ne_zero hi hj h
  apply full_has
  change i*w+j < w*w
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right w hi)

theorem finalPairsBlock_ne_zero (hi : i < w) (hj : j < w)
    (h : MustHit g [i,j] times) (ha : a.testBit i = true) (hb : b.testBit j = true) :
    finalPairsFrom w g pick fuel times (pairBlock w a b) ≠ 0 := by
  apply finalPairsFrom_ne_zero hi hj h
  rw [pairBlock_bit hi hj, ha, hb]
  rfl

theorem finalPairsAllowed_ne_zero (hi : i < w) (hj : j < w)
    (h : MustHit g [i,j] times) (ha : InMask [i,j] allowed) :
    finalPairsAllowed w g pick fuel times allowed ≠ 0 := by
  exact finalPairsBlock_ne_zero hi hj h (ha i (by simp)) (ha j (by simp))

theorem finalPairs_broadcast_ne_zero (hi : i < w) (hj : j < w)
    (h : MustHit g [i,j] times) (ha : allowed.testBit j = true) :
    finalPairsFrom w g pick fuel times (broadcast w w allowed) ≠ 0 := by
  apply finalPairsFrom_ne_zero hi hj h
  rw [Nat.mul_comm i w, ← testBit_digit hj, digit_broadcast (by omega) hi]
  simp [ha, mask_eq, hj]

end Nine.Search
