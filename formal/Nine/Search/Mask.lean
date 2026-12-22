import Nine.Search.Lift
import Nine.Search.Bits

/-!
One numerator can certify many children of a row. The bit for child j is
set only when every lifted coordinate meets the grid bound.
-/

namespace Nine.Search

variable {k m s a b : ℕ} {r : List ℕ}

theorem passing_index {t i stride : ℕ} (r : List ℕ)
    (hi : (passing a b m t r stride).testBit i = true) :
    ∃ j, i = j * stride ∧ ∀ x ∈ child m r j, a ≤ folded (2*m) (x*t) * b := by
  induction r generalizing i stride with
  | nil =>
    refine ⟨0, ?_, by simp [child]⟩
    change (1:ℕ).testBit i = true at hi
    have he : i = 0 := by
      by_contra h
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
        (show 1 < 2^i by exact Nat.one_lt_two_pow (by omega))).symm.trans hi)
    simp [he]
  | cons x xs ih =>
    let tail := passing a b m t xs (2*stride)
    let lo := if pass a b (2*m) t x then tail else 0
    let up := if pass a b (2*m) t (m-x) then tail <<< stride else 0
    change (lo ||| up).testBit i = true at hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hl|hu
    · unfold lo at hl
      split at hl
      · next hx =>
        obtain ⟨j,hj,hgood⟩ := ih hl
        refine ⟨2*j,by rw [hj]; ring,?_⟩
        rw [child, ite_eq_left (by omega : 2*j%2 = 0), show 2*j/2 = j by omega]
        rw [pass,Nat.ble_eq] at hx
        exact List.forall_mem_cons.mpr ⟨hx,hgood⟩
      · simp at hl
    · unfold up at hu
      split at hu
      · next hx =>
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hu
        obtain ⟨j,hj,hgood⟩ := ih hu.2
        refine ⟨2*j+1,?_,?_⟩
        · have : i = j * (2*stride) + stride := by omega
          rw [this]
          ring
        rw [child, ite_eq_right (by omega : (2*j+1)%2 ≠ 0), show (2*j+1)/2 = j by omega]
        rw [pass,Nat.ble_eq] at hx
        exact List.forall_mem_cons.mpr ⟨hx,hgood⟩
      · simp at hu

/-- If a division by the stride is exact, extract the certified child. -/
theorem passing_sound {t j : ℕ}
    (hi : (passing a b m t r 1).testBit j = true) :
    ∀ x ∈ child m r j, a ≤ folded (2*m) (x*t) * b := by
  obtain ⟨u,he,h⟩ := passing_index r hi
  rw [he, mul_one]
  exact h

theorem witnessMask_sound {t j : ℕ} {fixed : Bool}
    (h : (witnessMask fixed a b m t r).testBit j = true) :
    ∀ x ∈ header fixed (child m r j), a ≤ folded (2*m) (x*t) * b := by
  unfold witnessMask at h
  split at h
  · simp at h
  next hn =>
    have h' := passing_sound h
    cases fixed
    · exact h'
    simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, pass, Nat.ble_eq] at hn
    exact List.forall_mem_cons.mpr ⟨hn,h'⟩

theorem screen_sound {fuel mask t j : ℕ} {fixed : Bool}
    (hj : mask.testBit j = true)
    (hs : (screen fixed a b m r fuel t mask).testBit j ≠ true) :
    ∃ v, ∀ x ∈ header fixed (child m r j), a ≤ folded (2*m) (x*v) * b := by
  induction fuel generalizing mask t with
  | zero => exact (hs hj).elim
  | succ fuel ih =>
    rw [screen] at hs
    split at hs
    · next hz => simp only [beq_iff_eq] at hz; simp [hz] at hj
    · by_cases hb : (witnessMask fixed a b m t r).testBit j = true
      · exact ⟨t,witnessMask_sound hb⟩
      exact ih (eraseBits_keeps hj (Bool.eq_false_iff.mpr hb)) hs

end Nine.Search
