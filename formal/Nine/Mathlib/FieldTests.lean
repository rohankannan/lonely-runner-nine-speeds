import Nine.Compute.Tests
import Nine.Mathlib.Packed

/-! Proof of the simultaneous residue tests, using only Lean core. -/

namespace Nine.Packed

variable {w n z i q h x t a : Nat}

/- A mathematical description of the fields. This recursion is not used
by the executable residue tests. -/
private def packDigits (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + 2 ^ w * packDigits w n (fun i => f (i+1))

private theorem packDigits_add (w n : Nat) (f g : Nat → Nat) :
    packDigits w n f + packDigits w n g = packDigits w n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => simp [packDigits]
  | succ n ih =>
    rw [packDigits, packDigits, packDigits, ← ih (fun i => f (i+1)) (fun i => g (i+1)),
      Nat.mul_add]
    omega

private theorem packDigits_mul (w n a : Nat) (f : Nat → Nat) :
    a * packDigits w n f = packDigits w n (fun i => a * f i) := by
  induction n generalizing f with
  | zero => simp [packDigits]
  | succ n ih =>
    rw [packDigits, packDigits, Nat.mul_add, Nat.mul_left_comm a (2^w), ih]

private theorem packDigits_const (hw : 1 ≤ w) (n a : Nat) :
    a * ones w n = packDigits w n (fun _ => a) := by
  induction n with
  | zero => simp [ones, mask_eq, packDigits]
  | succ n ih =>
    rw [packDigits, ones_succ hw, Nat.mul_add, Nat.mul_one,
      Nat.mul_left_comm a (2^w), ih]

private theorem digit_packDigits {f : Nat → Nat}
    (hf : ∀ j < n, f j < 2 ^ w) (hi : i < n) :
    digit w (packDigits w n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have hzero := hf 0 (by omega)
    rw [packDigits]
    cases i with
    | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzero]
    | succ i =>
      rw [digit_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt hzero, Nat.zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

private theorem packDigits_lt {f : Nat → Nat}
    (hf : ∀ j < n, f j < 2 ^ w) :
    packDigits w n f < 2 ^ (w*n) := by
  induction n generalizing f with
  | zero => simp [packDigits]
  | succ n ih =>
    have hzero := hf 0 (by omega)
    have ht := ih (f := fun j => f (j+1)) (fun j hj => hf (j+1) (by omega))
    have hb := Nat.mul_le_mul_left (2 ^ w) ht
    rw [Nat.mul_succ] at hb
    rw [packDigits, Nat.mul_succ, Nat.add_comm (w*n), Nat.pow_add]
    omega

private theorem packDigits_eq {f : Nat → Nat} (hw : 1 ≤ w)
    (hf : ∀ j < n, f j < 2 ^ w) (hz : z < 2 ^ (w*n))
    (hd : ∀ j < n, digit w z j = f j) : z = packDigits w n f := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < w*n
  · have hi : k/w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])
    have he : digit w z (k/w) = digit w (packDigits w n f) (k/w) := by
      rw [hd _ hi, digit_packDigits hf hi]
    have hb := congrArg (fun y : Nat => y.testBit (k%w)) he
    rw [testBit_digit (Nat.mod_lt k hw), testBit_digit (Nat.mod_lt k hw),
      Nat.add_comm, Nat.mod_add_div] at hb
    exact hb
  · have ht : 2 ^ (w*n) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz ht),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packDigits_lt hf) ht)]

/- Kernel evaluation checks the closed form for these 128 fixed offsets. -/
set_option maxRecDepth 8192 in
private theorem strideOffsets_eq :
    strideOffsets = packDigits 129 128 (fun j => 2*j) := by rfl

/- Modulo 2^128-1, each shift by 129 places is a shift by one place. -/
private theorem packDigits_mod (n : Nat) (f : Nat → Nat) :
    packDigits 129 n f % mask 128 = packDigits 1 n f % mask 128 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have he : 2^129 % mask 128 = 2^1 % mask 128 := by rfl
    rw [packDigits, packDigits, Nat.add_mod, Nat.add_mod (f 0) (2^1 * _),
      Nat.mul_mod, Nat.mul_mod (2^1), he, ih]

private theorem packDigits_zero_iff (n : Nat) (f : Nat → Nat) :
    packDigits 129 n f = 0 ↔ packDigits 1 n f = 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [packDigits, packDigits, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      Nat.mul_eq_zero, ih]
    simp

private theorem gather_eq {y r : Nat} (hr : r ≤ mask 128)
    (he : y % mask 128 = r % mask 128) (hz : y = 0 ↔ r = 0) :
    gather y = r := by
  unfold gather
  by_cases hy : y = 0
  · rw [ite_eq_left hy, hz.mp hy]
  · have hp : r ≠ 0 := fun h => hy (hz.mpr h)
    have hm : 0 < mask 128 := by decide
    have hd : (y-1) % mask 128 = (r-1) % mask 128 := by
      calc
        _ = (y + (mask 128 - 1)) % mask 128 := by
          rw [show y + (mask 128 - 1) = (y-1) + mask 128 by omega, Nat.add_mod_right]
        _ = (r + (mask 128 - 1)) % mask 128 := by
          rw [Nat.add_mod, Nat.add_mod r, he]
        _ = _ := by
          rw [show r + (mask 128 - 1) = (r-1) + mask 128 by omega, Nat.add_mod_right]
    rw [ite_eq_right hy, hd, Nat.mod_eq_of_lt (show r-1 < mask 128 by omega)]
    omega

private theorem gather_packDigits (f : Nat → Nat) (hf : ∀ j < 128, f j < 2) :
    gather (packDigits 129 128 f) = packDigits 1 128 f := by
  apply gather_eq _ (packDigits_mod _ _) (packDigits_zero_iff _ _)
  have ht := packDigits_lt (w := 1) hf
  rw [mask_eq]
  omega

/- The scaled reciprocal overestimates 2^92/q by less than one. -/
private theorem reciprocal_bounds (hq : 0 < q) :
    2^92 ≤ q * reciprocal q ∧ q * reciprocal q ≤ 2^92 + q := by
  have he := Nat.lt_div_mul_add (a := 2^92 + q - 1) hq
  have hl := Nat.div_mul_le_self (2^92 + q - 1) q
  rw [Nat.mul_comm q, reciprocal, Nat.shiftLeft_eq, Nat.one_mul]
  omega

/-- The reciprocal and exact division give the same quotient on a field. -/
theorem reciprocal_div (hq : 0 < q) (ha : a*q < 2^92) :
    a * reciprocal q / 2^92 = a / q := by
  obtain ⟨hl, hu⟩ := reciprocal_bounds hq
  have hr := Nat.two_pow_pos 92
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    calc
      _ = a * (q * reciprocal q) := Nat.mul_left_comm _ _ _
      _ ≤ a * (2^92 + q) := Nat.mul_le_mul_left a hu
      _ < (a + 1) * 2^92 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ ((a / q + 1) * q) * 2^92 := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_div_mul_add hq
      _ = _ := by rw [Nat.mul_comm _ q, Nat.mul_assoc]
  · apply (Nat.le_div_iff_mul_le hr).mpr
    calc
      _ ≤ (a / q) * (q * reciprocal q) := Nat.mul_le_mul_left _ hl
      _ = (a / q * q) * reciprocal q := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self a q)

private theorem field_bounds (hq : 0 < q) (hq' : q < 2^27) (hx : x < q)
    (ht : t < 2^27) (hi : i < 128) (ha : a < q) :
    (x * (t + 2*i) + a)*q < 2^92 ∧
    (x * (t + 2*i) + a) * reciprocal q < 2^129 := by
  have hb : x * (t + 2*i) + a ≤ 2^28 * q := by
    rw [Nat.mul_comm (2^28)]
    calc
      _ ≤ q * (t + 2*i) + q :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt hx)) (Nat.le_of_lt ha)
      _ = q * (t + 2*i + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  constructor
  · have hm : 2^28 * q ≤ 2^28 * 2^27 := Nat.mul_le_mul_left _ (Nat.le_of_lt hq')
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hb hm) (Nat.le_of_lt hq'))
      (by decide)
  · have hu : q * reciprocal q ≤ 2^93 := by
      have := (reciprocal_bounds hq).2
      omega
    calc
      _ ≤ 2^28 * q * reciprocal q := Nat.mul_le_mul_right _ hb
      _ = 2^28 * (q * reciprocal q) := Nat.mul_assoc _ _ _
      _ ≤ 2^28 * 2^93 := Nat.mul_le_mul_left _ hu
      _ < 2^129 := by decide

private theorem shifted_floor (hq : 0 < q) (ha : a < q) (v : Nat) :
    (v+a) / q = v / q + if q ≤ v%q + a then 1 else 0 := by
  have he : v+a = (v%q + a) + q * (v/q) := by
    have := Nat.mod_add_div v q
    omega
  rw [he, Nat.add_mul_div_left _ _ hq, Nat.add_comm _ (v/q)]
  by_cases h : q ≤ v%q + a
  · have hl : 1 ≤ (v%q+a)/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using h)
    have hu : (v%q+a)/q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by
      have := Nat.mod_lt v hq
      omega)
    rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h, Nat.div_eq_of_lt (by omega : v%q+a < q)]

private theorem xor_succ_parity (k : Nat) :
    (decide ((k+1)%2 = 1) ^^ decide (k%2 = 1)) = true := by
  by_cases h : k%2 = 1
  · simp [h, show (k+1)%2 = 0 by omega]
  · simp [h, show (k+1)%2 = 1 by omega]

private theorem xor_floors (hq : 0 < q) (hh : 0 < h) (hh2 : 2*h ≤ q) (v : Nat) :
    (decide (((v+(q-h))/q)%2 = 1) ^^ decide (((v+(h-1))/q)%2 = 1)) = true ↔
      h ≤ v%q ∧ v%q ≤ q-h := by
  rw [shifted_floor hq (by omega : q-h < q), shifted_floor hq (by omega : h-1 < q)]
  by_cases h₁ : q ≤ v%q + (q-h)
  · rw [ite_eq_left h₁]
    by_cases h₂ : q ≤ v%q + (h-1)
    · rw [ite_eq_left h₂]
      simp [show ¬ v%q ≤ q-h by omega]
    · simp only [ite_eq_right h₂, Nat.add_zero, xor_succ_parity]
      have hqeq : q - h + h = q := Nat.sub_add_cancel (by omega)
      have hheq : h - 1 + 1 = h := Nat.sub_add_cancel hh
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => trivial⟩
  · have h₂ : ¬ q ≤ v%q + (h-1) := by omega
    rw [ite_eq_right h₁, ite_eq_right h₂]
    simp [show ¬ h ≤ v%q by omega]

private def scaledFields (q x t a : Nat) : Nat :=
  (x * (t * ones 129 128 + strideOffsets) + a * ones 129 128) * reciprocal q

private theorem packDigits_mul_right (w n a : Nat) (f : Nat → Nat) :
    packDigits w n f * a = packDigits w n (fun i => f i * a) := by
  rw [Nat.mul_comm, packDigits_mul]
  simp only [Nat.mul_comm a]

private theorem scaledFields_eq (q x t a : Nat) :
    scaledFields q x t a =
      packDigits 129 128 (fun j => (x * (t + 2*j) + a) * reciprocal q) := by
  unfold scaledFields
  rw [strideOffsets_eq, packDigits_const (by decide : 1 ≤ 129),
    packDigits_add, packDigits_mul, packDigits_const (by decide : 1 ≤ 129),
    packDigits_add, packDigits_mul_right]

private theorem testBit_scaledFields (hq : 0 < q) (hq' : q < 2^27) (hx : x < q)
    (ht : t < 2^27) (hi : i < 128) (ha : a < q) :
    (scaledFields q x t a).testBit (129*i+92) =
      decide (((x * (t+2*i) + a) / q) % 2 = 1) := by
  have hf (j) (hj : j < 128) := (field_bounds hq hq' hx ht hj ha).2
  have he := (field_bounds hq hq' hx ht hi ha).1
  rw [scaledFields_eq, ← testBit_digit (show 92 < 129 by decide),
    digit_packDigits hf hi, Nat.testBit_eq_decide_div_mod_eq, reciprocal_div hq he]

private def extract (u v : Nat) : Nat := ((u ^^^ v) >>> 92) &&& ones 129 128

private def comparison (u v j : Nat) : Bool :=
  u.testBit (129*j+92) ^^ v.testBit (129*j+92)

private theorem and_one (v : Nat) : v &&& 1 = (v.testBit 0).toNat := by
  rw [show v &&& 1 = v % 2 from and_mask_eq_mod v 1, Nat.testBit_zero]
  by_cases h : v % 2 = 1
  · simp [h]
  · simp [show v % 2 = 0 by omega]

private theorem digit_stride_ones (hi : i < 128) :
    digit 129 (ones 129 128) i = 1 := by
  simpa only [Nat.one_mul] using
    (digit_mul_ones (w := 129) (a := 1) (by decide) (by decide) hi)

private theorem extract_eq (u v : Nat) :
    extract u v = packDigits 129 128 (fun j => (comparison u v j).toNat) := by
  apply packDigits_eq (by decide)
  · intro j _
    exact Nat.lt_trans (Bool.toNat_lt _) (by decide)
  · apply Nat.lt_of_le_of_lt Nat.and_le_right
    simpa only [Nat.one_mul] using mul_ones_lt (w := 129) (a := 1)
      (by decide) (by decide) 128
  · intro j hj
    rw [extract, digit_and, digit_stride_ones hj, and_one,
      testBit_digit (by decide : 0<129), Nat.add_zero, Nat.testBit_shiftRight,
      Nat.add_comm 92 (129*j), Nat.testBit_xor]
    rfl

private theorem testBit_gather_extract (u v i : Nat) :
    (gather (extract u v)).testBit i = true ↔ i < 128 ∧ comparison u v i = true := by
  have hf : ∀ j < 128, (comparison u v j).toNat < 2^1 := fun j _ => Bool.toNat_lt _
  rw [extract_eq, gather_packDigits _ hf]
  by_cases hi : i < 128
  · have hb := testBit_digit (w := 1) (i := i) (j := 0)
      (z := packDigits 1 128 (fun j => (comparison u v j).toNat)) (by decide)
    rw [digit_packDigits hf hi, Nat.one_mul, Nat.add_zero] at hb
    rw [← hb]
    cases comparison u v i <;> simp [hi]
  · have hl : 2 ^ (1*128) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packDigits_lt hf) hl)]
    simp [hi]

/-- Under the fast-path bounds, the returned mask gives the exact results
on the entire set of 128 times, including both permitted endpoints. -/
theorem tests_iff (hq : 0 < q) (hh : 0 < h) (hh2 : 2*h ≤ q)
    (hq' : q < 2^27) (hx : x < q) (ht : t < 2^27) :
    (tests q h x t).testBit i = true ↔
      i < 128 ∧ h ≤ (x*(t+2*i))%q ∧ (x*(t+2*i))%q ≤ q-h := by
  have he : tests q h x t =
      gather (extract (scaledFields q x t (q-h)) (scaledFields q x t (h-1))) := by
    unfold tests
    rw [ite_eq_left (show q < 2^27 ∧ x < q ∧ t < 2^27 from ⟨hq', hx, ht⟩)]
    rfl
  rw [he, testBit_gather_extract]
  by_cases hi : i < 128
  · rw [comparison, testBit_scaledFields hq hq' hx ht hi (by omega : q-h < q),
      testBit_scaledFields hq hq' hx ht hi (by omega : h-1 < q),
      xor_floors hq hh hh2]
  · simp [hi]

/-- Outside the fast-path bounds the function returns zero, so a set bit
is an unconditional witness for positive thresholds up to half the modulus. -/
theorem tests_sound {q h x t i : Nat} (hq : 0<q) (hh : 0<h) (hh2 : 2*h ≤ q)
    (ht : (tests q h x t).testBit i = true) :
    i < 128 ∧ h ≤ (x*(t+2*i))%q ∧ (x*(t+2*i))%q ≤ q-h := by
  by_cases hc : q < 2^27 ∧ x < q ∧ t < 2^27
  · exact (tests_iff hq hh hh2 hc.1 hc.2.1 hc.2.2).mp ht
  · simp only [tests, ite_eq_right hc, Nat.zero_testBit] at ht
    contradiction

theorem gather_lt (y : Nat) : gather y < 2^128 := by
  have hm : 0 < mask 128 := by decide
  have hr := Nat.mod_lt (y-1) hm
  have hl := mask_lt 128
  unfold gather
  split <;> omega

theorem tests_lt (q h x t : Nat) : tests q h x t < 2^128 := by
  unfold tests
  split
  · exact gather_lt _
  · exact Nat.two_pow_pos _

end Nine.Packed
