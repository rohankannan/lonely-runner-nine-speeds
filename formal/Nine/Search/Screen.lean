import Nine.Compute.Screen
import Nine.Mathlib.FieldTests
import Nine.Search.Branch
import Nine.Search.Table

/-! Each 129-bit field corresponds to one choice of lifts. A set bit
in the data portion of a field certifies a numerator for exactly that choice. -/

namespace Nine.Search
open Nine.Packed
variable {k q p m n h t j i a fuel z : ℕ} {r : List ℕ} {fixed : Bool}

theorem tmask_eq (q h t x) : tmask q h t x = tests q h x t := by
  cases x <;> rfl

theorem lines_keep {f : ℕ → ℕ} {s : ℕ} (hs : s < n) (hjmax : j < 2^r.length)
    (hb : (digit 129 (lines f m r n z) (s+n*j)).testBit i = true) :
    (digit 129 z s).testBit i = true ∧ ∀ x ∈ child m r j, (f x).testBit i = true := by
  induction r generalizing n z s j with
  | nil =>
    simp only [List.length_nil,pow_zero] at hjmax
    simpa [lines,child,show j = 0 by omega] using hb
  | cons a r ih =>
    rw [lines] at hb
    let s' := s + n * (j%2)
    have hj : j = j%2 + 2*(j/2) := (Nat.mod_add_div j 2).symm
    have he : s+n*j = s'+2*n*(j/2) := by
      calc
        _ = s+n*(j%2+2*(j/2)) := by rw [← hj]
        _ = _ := by unfold s'; ring
    have hs' : s' < 2*n := by
      rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with hh|hh <;> simp [s',hh] <;> omega
    rw [he] at hb
    rw [List.length_cons,pow_succ] at hjmax
    obtain ⟨h₁,h₂⟩ := ih hs' (by omega : j/2 < 2^r.length) hb
    rw [digit_duplicate (by decide) hs',Nat.testBit_and,Bool.and_eq_true] at h₁
    have hmod : s'%n = s := by
      rw [show s' = s+n*(j%2) from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
    rw [hmod] at h₁
    refine ⟨h₁.1,?_⟩
    rw [child,List.forall_mem_cons]
    refine ⟨?_,h₂⟩
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with hh|hh
    · simpa [s',hh,hs] using h₁.2
    simpa [s',hh] using h₁.2

theorem block_bit (hj : j < 2^r.length)
    (hb : (digit 129 (block fixed m h t r) j).testBit i = true) :
    ∀ x ∈ header fixed (child m r j), (tests (2*m) h x t).testBit i = true := by
  let f := tmask (2*m) h t
  let z := if fixed then f 1 else Packed.mask 128
  have hh : (digit 129 (lines f m r 1 z) (0+1*j)).testBit i = true := by
    rw [one_mul,zero_add]
    exact hb
  obtain ⟨ha,hrow⟩ := lines_keep (by decide : 0 < 1) hj hh
  simp only [f,tmask_eq] at hrow
  cases fixed
  · exact hrow
  rw [header,ite_eq_left rfl, List.forall_mem_cons]
  refine ⟨?_,hrow⟩
  simpa only [z,ite_true,f,tmask_eq,digit_zero,
      Nat.mod_eq_of_lt (Nat.lt_trans (tests_lt _ _ _ _)
        (by decide : 2^128 < (2:ℕ)^129))] using ha

theorem fieldAll_sound {check : ℕ → Bool} (ha : fieldAll fuel a check = true)
    (hj : a.testBit (129*j+128) = true) : check j = true := by
  induction fuel generalizing a with
  | zero => simp only [fieldAll,beq_iff_eq] at ha; simp [ha] at hj
  | succ fuel ih =>
    rw [fieldAll] at ha
    split at ha
    · next he => simp only [beq_iff_eq] at he; simp [he] at hj
    rw [Bool.and_eq_true] at ha
    by_cases h : pickField a = j
    · exact h ▸ ha.1
    exact ih ha.2 (dropBit_keeps hj (by change 129 * pickField a + 128 ≠ _; omega))

theorem top_has (hj : j < n) : (Packed.top 129 n).testBit (129*j+128) = true := by
  rw [← testBit_digit (by decide : 128 < 129), digit_top (by decide) hj]
  exact Nat.testBit_two_pow_self

theorem filtered_missing (hj : j < 2^r.length) (hn : n = 2^r.length)
    (ha : a.testBit (129*j+128) = true)
    (hf : (filtered fixed m h n r fuel t a).testBit (129*j+128) ≠ true) :
    ∃ b i, ∀ x ∈ header fixed (child m r j), (tests (2*m) h x b).testBit i = true := by
  induction fuel generalizing t a with
  | zero => exact (hf ha).elim
  | succ fuel ih =>
    rw [filtered] at hf
    split at hf
    · next h0 => simp only [beq_iff_eq] at h0; simp [h0] at ha
    let z := block fixed m h t r
    by_cases hz : digit 129 z j = 0
    · have ht := testBit_zeros (by decide : 1 ≤ 129) (show j < n from hn.symm ▸ hj) hz
      exact ih (a:=a &&& zeros 129 n z) (by rw [Nat.testBit_and,ha,ht]; rfl) hf
    let b := digit 129 z j
    exact ⟨t,b.log2,block_bit hj (Nat.testBit_log2 hz)⟩

theorem scan_sound {check : List ℕ → Bool}
    (hm : 0 < m) (hd : 2*m ∣ Nine.top p) (he : fixed = true → 2 ∣ m)
    (hc : ∀ row, check row = true → Safe k p (2*m) row)
    (hscan : scan fixed k m r check = true) : Safe k p m (header fixed r) := by
  intro v hi hr
  have hl : ∃ j < 2^r.length, Represents v (2*m) (header fixed (child m r j)) := by
    cases fixed
    · exact Represents.lift hm hr
    · exact Represents.lift_one hm (he rfl) hr
  obtain ⟨j,hj,hrep⟩ := hl
  let h := threshold k (2*m)
  let t := if fixed then Nat.lor h 1 else 1
  let n := 2^r.length
  let a := filtered fixed m h n r ((m+256-t)/256) t (Packed.top 129 n)
  rw [scan] at hscan
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hscan
  obtain ⟨⟨⟨hh,hh2⟩,hmin⟩,hcheck⟩ := hscan
  by_cases hb : a.testBit (129*j+128) = true
  · exact hc _ (fieldAll_sound hcheck hb) _ hi hrep
  obtain ⟨b,i,hbit⟩ := filtered_missing hj rfl (top_has hj) hb
  have hm' : 0 < 2*m := by omega
  apply Killed.mono _ hd
  refine grid_reject (s:=b+2*i) hm' ?_ v hrep
  intro x hx
  obtain ⟨_,h₁,h₂⟩ := tests_sound hm' hh hh2 (hbit _ hx)
  apply le_trans hmin
  apply Nat.mul_le_mul_right
  unfold folded
  omega

end Nine.Search
