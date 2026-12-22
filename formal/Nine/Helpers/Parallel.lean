import Nine.Helpers.Thin
import Nine.Helpers.Basic

namespace Nine

/-- The multiplier divides the step because the first multiple occurs. -/
private theorem consecutive_of_pos_mul {ι : Type} {v : ι → ℤ} {r : ℤ}
    (hr : 0 < r) (h : Consecutive (fun j => r * v j)) : Consecutive v := by
  obtain ⟨d, hd, ha, hb⟩ := h
  obtain ⟨j, hj⟩ := hb 1 le_rfl (by decide)
  rw [abs_mul, abs_of_pos hr, one_mul] at hj
  have hp : 0 < |v j| := pos_of_mul_pos_right (hj.symm ▸ hd) hr.le
  have cancel (i : ι) (a : ℤ) (he : |r * v i| = a * d) : |v i| = a * |v j| := by
    rw [abs_mul, abs_of_pos hr] at he
    apply mul_left_cancel₀ hr.ne'
    rw [he, ← hj]
    ring
  refine ⟨|v j|, hp, ?_, ?_⟩
  · intro i
    obtain ⟨a, h₁, h₂, he⟩ := ha i
    exact ⟨a, h₁, h₂, cancel i a he⟩
  · intro a h₁ h₂
    obtain ⟨i, he⟩ := hb a h₁ h₂
    exact ⟨i, cancel i a he⟩

/-- A nonzero integer vector parallel to a primitive positive tuple is an
integer multiple. After folding, the multiplier is positive and a winning
time rescales back to the original tuple. -/
theorem parallel_transfer {k : ℕ} {v w : Fin k → ℤ}
    (hv : Eligible v) (hg : Primitive v) (hn : ∃ i, w i ≠ 0) (hp : ¬ Independent v w) :
    Eligible (fun i => |w i|) ∧ (Wins (fun i => |w i|) (goal k) → Wins v (goal k)) := by
  obtain ⟨i, hi⟩ := hn
  have cross (j : Fin k) : w i * v j = v i * w j := by
    rw [mul_comm]
    by_contra hne
    exact hp ⟨j, i, hne⟩
  have hdiv : v i ∣ w i := by
    apply primitive_cancel hg (hv.pos i)
    intro j
    exact Int.modEq_zero_iff_dvd.mpr ⟨w j, cross j⟩
  obtain ⟨s, hs⟩ := hdiv
  have hs' : s ≠ 0 := by
    intro hzero
    exact hi (by rw [hs, hzero, mul_zero])
  have hw (j : Fin k) : w j = s * v j := by
    apply mul_left_cancel₀ (hv.pos i).ne'
    rw [← cross j, hs, mul_assoc]
  let r := |s|
  have hr : 0 < r := abs_pos.mpr hs'
  have hfold : (fun j => |w j|) = (fun j => r * v j) := by
    funext j
    rw [hw, abs_mul, abs_of_pos (hv.pos j)]
  rw [hfold]
  constructor
  · refine ⟨fun j => mul_pos hr (hv.pos j), ?_, ?_, ?_⟩
    · intro j l he
      exact hv.inj (mul_left_cancel₀ hr.ne' he)
    · intro hk hc
      exact hv.eight hk (consecutive_of_pos_mul hr hc)
    · intro hk j l m hjl hjm hlm a b c ha hb hc he
      apply hv.nine hk j l m hjl hjm hlm a b c ha hb hc
      apply mul_left_cancel₀ hr.ne'
      rw [mul_zero]
      calc
        _ = a * (r * v j) + b * (r * v l) + c * (r * v m) := by ring
        _ = 0 := he
  · rintro ⟨t, ht⟩
    refine ⟨(r : ℝ) * t, fun j => ?_⟩
    have he : (v j : ℝ) * ((r : ℝ) * t) = ((r * v j : ℤ) : ℝ) * t := by
      rw [Int.cast_mul]
      ring
    rw [he]
    exact ht j

end Nine
