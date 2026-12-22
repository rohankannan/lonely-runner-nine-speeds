import Nine.Certificates.Initial

/-! Initial unconditional rows of the induction. -/

namespace Nine

theorem Earlier.next {k : ℕ} (he : Earlier k) (h : Stage k) : Earlier (k+1) := by
  intro j hj hjk
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hl|rfl
  · exact he _ hj hl
  exact h

theorem below_two : Earlier 2 := by
  intro j hj hjk
  rw [show j = 1 by omega]
  exact stage_one

theorem below_three : Earlier 3 := below_two.next (stage_two below_two)

theorem below_four : Earlier 4 :=
  below_three.next (row_step (by decide) (by decide) below_three done_3)

theorem below_five : Earlier 5 :=
  below_four.next (row_step (by decide) (by decide) below_four done_4)

theorem below_six : Earlier 6 :=
  below_five.next (row_step (by decide) (by decide) below_five done_5)

theorem below_seven : Earlier 7 :=
  below_six.next (row_step (by decide) (by decide) below_six done_6)

end Nine
