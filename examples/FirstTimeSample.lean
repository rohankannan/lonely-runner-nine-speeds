import Nine.Applications.FirstTime
import Example

namespace NineExample
open Nine.FirstTime

theorem solved : solve speeds = 5 / 171 := by decide +kernel

/-- The general solver allows repetitions and equality at both endpoints. -/
example : solve (fun i : Fin 3 => if i.val = 0 then 1 else 8) = 1 / 9 := by
  decide +kernel

theorem earliest :
    IsLeast {t : ℝ | 0 ≤ t ∧ Nine.Good speeds t} ((5 : ℝ) / 171) := by
  have h := isLeast_of_exists admissible.1 ⟨_, by norm_num, clearance⟩
  rw [solved] at h
  push_cast at h
  exact h

/-- The disallowed tuple 1 through 9 has no time meeting the stronger target. -/
theorem excluded_example : ¬ ∃ s : ℝ, 0 ≤ s ∧ Nine.Good (fun i : Fin 9 => i.val+1) s := by
  rw [← solve_lt_one_iff (by intro i; omega)]
  decide +kernel

#print axioms NineExample.solved
#print axioms NineExample.earliest
#print axioms NineExample.excluded_example

end NineExample
