import Nine.Compute.Tables
import Nine.Mathlib.FieldTests
import Nine.Search.Prime

/-! Correctness of the packed tables and the incremental neighbor update. -/

namespace Nine.Search

variable {p h b w i j n x : ℕ}

private theorem full_iff : (full w).testBit j = true ↔ j < w := by
  change ((1 <<< w) - 1).testBit j = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private theorem erase_iff {a c : ℕ} :
    (eraseBits a c).testBit j = true ↔ a.testBit j = true ∧ ¬ c.testBit j = true := by
  change (a ^^^ (a &&& c)).testBit j = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit j <;> cases c.testBit j <;> decide

private theorem tableRow_spec (hp : p < 256) (hh : 0 < h) (h₂ : 2*h ≤ p) :
    (tableRow p h x).testBit j = true ↔ j < width p ∧ h ≤ folded p (j*x) := by
  have hp₀ : 0 < p := by omega
  have hx := Nat.mod_lt x hp₀
  have he : (x%p * (0 + 2*j)) % (2*p) = 2 * ((j*x)%p) := by
    rw [Nat.zero_add, Nat.mul_left_comm, Nat.mul_mod_mul_left, Nat.mod_mul_mod,
      Nat.mul_comm x j]
  change (Packed.tests (2*p) (2*h) (x%p) 0 &&& full (width p)).testBit j = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, full_iff,
    Packed.tests_iff (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide), he]
  unfold width folded
  have := Nat.mod_lt (j*x) hp₀
  omega

private theorem tableRows_eq {row : ℕ → ℕ} {f : ℕ → ℕ → Bool}
    (hr : ∀ i < n, row i = bitsFor (f i) w) :
    tableRows w row n = pack w f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.lor (tableRows w row n) (Nat.shiftLeft (row n) (n*w)) = _
    rw [pack, hr n (by omega), ih (fun i hi => hr i (by omega))]

private theorem ceiling_le {a d u : ℕ} (hd : 0 < d) :
    (a + (d - 1)) / d ≤ u ↔ a ≤ u*d := by
  rw [Nat.div_le_iff_le_mul hd]
  omega

theorem gridData_eq (k p : ℕ) :
    gridData k p = pack (width p) (pass (numer k * p) (denom k) p) (width p) := by
  unfold gridData
  dsimp only
  split
  · next hc =>
    have hd : 0 < denom k := by
      unfold denom
      split
      · decide
      · split <;> omega
    apply tableRows_eq
    intro y _
    apply Nat.eq_of_testBit_eq
    intro z
    apply Bool.eq_iff_iff.mpr
    rw [tableRow_spec hc.2.2 hc.1 hc.2.1, bitsFor_spec, pass, Nat.ble_eq, ceiling_le hd]
    rfl
  · rfl

private theorem full_square (hj : j < w) :
    (full (w*w)).testBit (i*w+j) = true ↔ i < w := by
  rw [full_iff]
  by_cases hi : i < w
  · have ht := Nat.mul_le_mul_right w hi
    rw [Nat.succ_mul] at ht
    omega
  · have ht := Nat.mul_le_mul_right w (Nat.le_of_not_gt hi)
    omega

private theorem packed_ext {data : ℕ} {f : ℕ → ℕ → Bool} (hw : 0 < w)
    (ht : ∀ i j, j < w → (data.testBit (i*w+j) = true ↔ i < w ∧ f i j = true)) :
    data = pack w f w := by
  apply Nat.eq_of_testBit_eq
  intro u
  have he : u / w * w + u % w = u := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  apply Bool.eq_iff_iff.mpr
  rw [← he, ht _ _ (Nat.mod_lt _ hw), pack_spec (Nat.mod_lt _ hw)]

/- The incremental table removes exactly the edges of folded quotient b. -/

private theorem address_eq {u v : ℕ} (hv : v < w) (hj : j < w) :
    u*w+v = i*w+j ↔ u = i ∧ v = j := by
  rcases lt_trichotomy u i with h|h|h
  · have hh := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at hh
    omega
  · simp [h]
  · have hh := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at hh
    omega

private theorem layer_step (p b n : ℕ) :
    ratioLayer p b (n+1) = ratioLayer p b n |||
      ((1 <<< ((n+1)*width p + folded p (b*(n+1)))) |||
       (1 <<< (folded p (b*(n+1))*width p + (n+1)))) := by
  let a := b*(n+1)
  have he : (if Nat.ble (a%p+a%p) p then a%p else p-a%p) = folded p a := by
    unfold folded
    simp only [Nat.ble_eq]
    split <;> omega
  change ratioLayer p b n |||
      ((1 <<< ((n+1)*width p + (if Nat.ble (a%p+a%p) p then a%p else p-a%p))) |||
       (1 <<< ((if Nat.ble (a%p+a%p) p then a%p else p-a%p)*width p + (n+1)))) = _
  rw [he]

private theorem layer_spec (hn : n < width p) (hj : j < width p) :
    (ratioLayer p b n).testBit (i*width p+j) = true ↔
      (0 < i ∧ i ≤ n ∧ folded p (b*i) = j) ∨ (0 < j ∧ j ≤ n ∧ folded p (b*j) = i) := by
  induction n with
  | zero =>
    change (0:ℕ).testBit _ = true ↔ _
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega
  | succ n ih =>
    have hz : folded p (b*(n+1)) < width p := by
      have := folded_le p (b*(n+1))
      unfold width
      omega
    rw [layer_step, Nat.testBit_or, Bool.or_eq_true, ih (by omega),
      Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.one_mul, Nat.testBit_two_pow, Nat.testBit_two_pow,
      decide_eq_true_eq, decide_eq_true_eq, address_eq hz hj, address_eq hn hj]
    by_cases hi : i = n+1 <;> by_cases hj' : j = n+1
    · subst i j
      omega
    · subst i
      omega
    · subst j
      omega
    · omega

private theorem folded_small (hp : 0 < p) (hx : x < width p) : folded p x = x := by
  unfold width at hx
  unfold folded
  rw [Nat.mod_eq_of_lt (by omega : x < p), min_eq_left (by omega)]

private theorem folded_undo {u v : ℕ} (hp : 0 < p) (hx : x < width p)
    (he : folded p (u*v) = 1) : folded p (folded p (x*u) * v) = x := by
  rw [folded_mul _ _ _ hp, Nat.mul_assoc, Nat.mul_comm x, ← folded_mul _ _ _ hp,
    he, Nat.one_mul, folded_small hp hx]

private theorem ratio_eq (hp : 0 < p) (hu : unitsOK p = true)
    (hb : 1 < b) (hb' : b < width p) (hi : i < width p) (hj : j < width p) :
    folded p (j * reciprocal p i) = b ↔ 0 < i ∧ folded p (b*i) = j := by
  by_cases h : i = 0
  · subst i
    rw [show reciprocal p 0 = 0 from rfl, Nat.mul_zero]
    simp [folded, show (0:ℕ) ≠ b by omega]
  have hpos : 0 < i := Nat.pos_of_ne_zero h
  have he := (unit_at hu ⟨hpos,hi⟩).2
  constructor
  · intro hr
    refine ⟨hpos,?_⟩
    rw [← hr]
    apply folded_undo hp hj
    rwa [Nat.mul_comm]
  · rintro ⟨_,hr⟩
    rw [← hr]
    exact folded_undo hp hb' he

private theorem ratio_step (hp : 0 < p) (hu : unitsOK p = true)
    (hb : 1 < b) (hb' : b < width p) (hi : i < width p) (hj : j < width p) :
    ratioOK p (b+1) i j = true ↔
      ratioOK p b i j = true ∧ ¬(0 < i ∧ folded p (b*i) = j) := by
  rw [← ratio_eq hp hu hb hb' hi hj]
  simp only [ratioOK, Bool.or_eq_true, Nat.ble_eq]
  omega

theorem advanceData_eq {old : ℕ} (hp : 0 < p) (hu : unitsOK p = true)
    (hb : 1 < b) (hb' : b < width p)
    (hold : old = pack (width p) (compatible p b) (width p)) :
    advanceData p b old = pack (width p) (compatible p (b+1)) (width p) := by
  apply packed_ext (by omega)
  intro i j hj
  change (eraseBits old (ratioLayer p b (width p - 1))).testBit _ = true ↔ _
  rw [hold, erase_iff, pack_spec hj, layer_spec (by omega) hj]
  by_cases hi : i < width p
  · have hi' : i ≤ width p - 1 := by omega
    have hj' : j ≤ width p - 1 := by omega
    simp only [hi, hi', hj', true_and, compatible, Bool.and_eq_true,
      ratio_step hp hu hb hb' hi hj, ratio_step hp hu hb hb' hj hi]
    tauto
  · simp [hi]

/- Extracting the reflected column of an arbitrary row. -/

private theorem one_bit : (1:ℕ).testBit j = true ↔ j = 0 := by
  change (2^0:ℕ).testBit j = true ↔ _
  rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

private theorem ones_bit (hj : j < w) :
    (Packed.ones w n).testBit (i*w+j) = true ↔ i < n ∧ j = 0 := by
  have hw : 1 ≤ w := by omega
  have hlt := Nat.one_lt_two_pow (show w ≠ 0 by omega)
  by_cases hi : i < n
  · have he : Packed.digit w (Packed.ones w n) i = 1 := by
      simpa only [Nat.one_mul] using Packed.digit_mul_ones hw hlt hi
    rw [Nat.mul_comm i, ← Packed.testBit_digit hj, he, one_bit]
    simp [hi]
  · have hl : Packed.ones w n < 2^(i*w+j) := by
      have h₁ : Packed.ones w n < 2^(w*n) := by
        simpa only [Nat.one_mul] using Packed.mul_ones_lt hw hlt n
      have h₂ := Nat.mul_le_mul_left w (Nat.le_of_not_gt hi)
      exact Nat.lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by decide)
        (by rw [Nat.mul_comm i]; omega))
    simp [Nat.testBit_lt_two_pow hl, hi]

private theorem top_spread_bit (hj : j < w) (d x : ℕ) :
    (((x >>> d) &&& 1) <<< (w*d)).testBit (i*w+j) = true ↔
      i = d ∧ j = 0 ∧ x.testBit i = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_and, Bool.and_eq_true, one_bit, Nat.testBit_shiftRight]
  constructor
  · rintro ⟨h,ht,hz⟩
    have he : i*w+j = d*w+0 := by rw [Nat.mul_comm d]; omega
    obtain ⟨rfl,rfl⟩ := (address_eq hj (by omega : 0 < w)).mp he
    rw [hz, Nat.add_zero] at ht
    exact ⟨rfl,rfl,ht⟩
  · rintro ⟨rfl,rfl,h⟩
    rw [Nat.mul_comm w]
    simp [h]

private theorem spread_bit (hw : 1 < w) (hj : j < w) :
    (pairSpread w x).testBit (i*w+j) = true ↔
      i < w ∧ j = 0 ∧ x.testBit i = true := by
  let d := w-1
  change ((Packed.broadcast d d x &&& Packed.ones w d) |||
    (((x >>> d) &&& 1) <<< (w*d))).testBit (i*w+j) = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    ones_bit hj, top_spread_bit hj]
  have low (hi : i < d) :
      (Packed.broadcast d d x).testBit (i*w+0) = x.testBit i := by
    have he : i*w+0 = d*i+i := by
      rw [Nat.add_zero, Nat.mul_comm i, ← Nat.succ_mul d, show d.succ = w by omega]
    rw [he, ← Packed.testBit_digit hi, Packed.digit_broadcast (by omega) hi,
      Nat.testBit_and, Packed.mask_eq, Nat.testBit_two_pow_sub_one]
    simp [hi]
  constructor
  · rintro (⟨h,hi,rfl⟩ | ⟨he,rfl,ht⟩)
    · rw [low hi] at h
      exact ⟨by omega,rfl,h⟩
    · exact ⟨by omega,rfl,ht⟩
  · rintro ⟨hi,rfl,h⟩
    by_cases he : i = d
    · exact Or.inr ⟨he,rfl,h⟩
    · exact Or.inl ⟨(low (by omega)).trans h,by omega,rfl⟩

private theorem line_bit {y r : ℕ} (hj : j < w)
    (hr : ∀ t, r.testBit t = true → t < w) :
    (r <<< (y*w)).testBit (i*w+j) = true ↔ i = y ∧ r.testBit j = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h,ht⟩
    obtain ⟨he,hz⟩ := (address_eq (i := i) (u := y) (hr _ ht) hj).mp
      (Nat.add_sub_of_le h)
    rw [hz] at ht
    exact ⟨he.symm,ht⟩
  · rintro ⟨rfl,ht⟩
    simp [ht]

private theorem column_bit {y r : ℕ} (hw : 1 < w) (hj : j < w) (hy : y < w) :
    (pairSpread w r <<< y).testBit (i*w+j) = true ↔
      j = y ∧ i < w ∧ r.testBit i = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h,ht⟩
    let k := i*w+j-y
    have hk : k/w*w+k%w = k := by rw [Nat.mul_comm, Nat.div_add_mod]
    change (pairSpread w r).testBit k = true at ht
    rw [← hk] at ht
    obtain ⟨hi,hz,hb⟩ := (spread_bit hw (Nat.mod_lt _ (by omega : 0<w))).mp ht
    have he : k/w*w+y = i*w+j := by
      rw [hz, Nat.add_zero] at hk
      rw [hk]
      dsimp [k]
      omega
    obtain ⟨he₁,he₂⟩ := (address_eq hy hj).mp he
    rw [he₁] at hi hb
    exact ⟨he₂.symm,hi,hb⟩
  · rintro ⟨rfl,hi,hb⟩
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_cancel]
    simpa only [Nat.add_zero] using
      (spread_bit hw (by omega : 0 < w)).mpr ⟨hi,rfl,hb⟩

private theorem symmetricRows_spec {row : ℕ → ℕ} (hw : 1 < w) (hn : n ≤ w)
    (hi : i < w) (hj : j < w) (hr : ∀ y t, (row y).testBit t = true → t < w) :
    (symmetricRows w row n).testBit (i*w+j) = true ↔
      (i < n ∧ (row i).testBit j = true) ∨ (j < n ∧ (row j).testBit i = true) := by
  induction n with
  | zero =>
    change (0:ℕ).testBit _ = true ↔ _
    simp
  | succ n ih =>
    change (symmetricRows w row n |||
      ((row n <<< (n*w)) ||| (pairSpread w (row n) <<< n))).testBit (i*w+j) = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih (by omega), Nat.testBit_or,
      Bool.or_eq_true, line_bit hj (hr n), column_bit hw hj hn]
    simp only [hi, true_and]
    by_cases he : i = n <;> by_cases he' : j = n <;> subst_vars <;> grind

private theorem badRatioRow_spec (hp : p < 256) (hb : 2 < b) (hb' : 2*b ≤ p) :
    (badRatioRow p b i).testBit j = true ↔ j < width p ∧ ¬ ratioOK p b i j = true := by
  rw [badRatioRow, erase_iff, tableRow_spec hp (by decide) (by omega),
    tableRow_spec hp (by omega) hb']
  simp only [ratioOK, Bool.or_eq_true, Nat.ble_eq]
  omega

theorem neighborData_eq (p b : ℕ) :
    neighborData p b = pack (width p) (compatible p b) (width p) := by
  have hw : 0 < width p := by unfold width; omega
  unfold neighborData
  dsimp only
  rw [show Nat.mul (width p) (width p) = width p * width p from rfl]
  split
  · next hb =>
    apply packed_ext hw
    intro i j hj
    rw [full_square hj]
    have hc (u v : ℕ) : ratioOK p b u v = true := by
      simp only [ratioOK, Bool.or_eq_true, Nat.ble_eq]
      omega
    simp [compatible, hc]
  split
  · next h =>
    rename_i hb
    have hb' : 2 < b := by omega
    have hw' : 1 < width p := by unfold width; omega
    have hr (y t : ℕ) (ht : (badRatioRow p b y).testBit t = true) : t < width p :=
      ((badRatioRow_spec h.2 hb' h.1).mp ht).1
    apply packed_ext hw
    intro i j hj
    rw [erase_iff, full_square hj]
    by_cases hi : i < width p
    · rw [symmetricRows_spec hw' (Nat.le_refl _) hi hj hr,
        badRatioRow_spec h.2 hb' h.1, badRatioRow_spec h.2 hb' h.1]
      simp [hi, hj, compatible]
    · simp [hi]
  · rfl

end Nine.Search
