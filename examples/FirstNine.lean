import Nine
import Example

/-- Recover earliest clearance directly from the general nine-runner theorem. -/
theorem first_time_for_example :
    IsLeast {t : ℝ | 0 ≤ t ∧ Nine.Good NineExample.speeds t} ((5 : ℝ) / 171) := by
  have h := (Nine.earliest_time _ NineExample.admissible).2.2
  have computed : Nine.FirstTime.solve NineExample.speeds = 5 / 171 := by decide +kernel
  rw [computed] at h
  push_cast at h
  exact h

#print axioms first_time_for_example
