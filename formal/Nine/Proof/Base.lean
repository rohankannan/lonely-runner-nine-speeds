import Nine.Helpers.ShiftInduction

/-! The first two cases need no finite exhaustion. -/

namespace Nine

theorem stage_one : Stage 1 := by
  intro v hv
  have hp : 0 < (v 0 : ℝ) := by exact_mod_cast hv.pos 0
  refine ⟨(1/2) / (v 0 : ℝ), fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi, mul_div_cancel₀ _ hp.ne', UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  rw [Int.fract_eq_self.mpr (by constructor <;> norm_num)]
  norm_num [goal, numer, denom]

theorem stage_two (he : Earlier 2) : Stage 2 := by
  apply primitive_reduction (by decide)
  intro v hv hg
  by_cases h : ∀ i, ¬ (3:ℤ) ∣ v i
  · let x := fun i => (v i).toNat
    have hx : (fun i => (x i : ℤ)) = v := abs_toNat hv.pos
    have hc : Clears x 3 1 := by
      intro i
      have hh : ¬ 3 ∣ x i := by
        intro hd
        apply h i
        rw [← hx]
        change (3:ℤ) ∣ (x i : ℤ)
        exact_mod_cast hd
      have hl := Nat.mod_lt (x i) (by decide : 0 < 3)
      have hn : x i % 3 ≠ 0 := fun hh' => hh (Nat.dvd_of_mod_eq_zero hh')
      norm_num [foldedRow, folded, numer, denom]
      omega
    rw [← hx]
    exact hc.wins (by decide)
  · push Not at h
    apply solve_shift le_rfl (by decide) he hv hg (by decide : 1 < 3)
    have cost (i : Fin 2) : shiftCost (numer 2) (denom 2) 3 (v i) ≤ 2 := by
      by_cases hd : (3:ℤ) ∣ v i
      · simp [shiftCost,hd]
      have hh : Nat.Coprime 3 (v i).natAbs := by
        rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
        intro hdiv
        apply hd
        exact Int.natAbs_dvd_natAbs.mp hdiv
      simp [shiftCost, hd, hh, numer, denom]
    rw [Fin.sum_univ_two]
    obtain ⟨i,hi⟩ := h
    have hzero : shiftCost (numer 2) (denom 2) 3 (v i) = 0 := by simp [shiftCost, hi]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [hzero,zero_add]
      exact Nat.lt_succ_of_le (cost 1)
    · rw [hzero,add_zero]
      exact Nat.lt_succ_of_le (cost 0)

end Nine
