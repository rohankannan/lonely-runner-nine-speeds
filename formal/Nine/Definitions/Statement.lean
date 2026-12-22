import Mathlib.Analysis.Normed.Group.AddCircle

/-!
Given nine distinct positive integer speeds, none of which is the sum of two distinct others, must there exist a time when all nine runners are simultaneously at least (1/9) of a lap from their common starting point on a circular track?
-/
namespace Nine

/-- Positive distinct speeds with the stated restriction on *distinct* summands. -/
def Admissible (v : Fin 9 → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ Function.Injective v ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i + v j ≠ v k

/-- The unit-circle metric gives the shorter of the two distances to the starting point. -/
def Good {ι : Type} (v : ι → ℕ) (t : ℝ) : Prop :=
  ∀ i, (1 : ℝ) / 9 ≤ dist ((((v i : ℝ) * t) : UnitAddCircle)) 0

/-- The affirmative answer to the exact question. -/
def Target : Prop :=
  ∀ v : Fin 9 → ℕ, Admissible v → ∃ t : ℝ, 0 ≤ t ∧ Good v t

end Nine
