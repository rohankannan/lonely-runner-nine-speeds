import Nine.Definitions.Statement

/-!
Interfaces for the modular sieve. All thresholds are distances on the unit circle.
-/

namespace Nine

variable {ι : Type}

/-- A common time for a finite family of signed speeds. -/
def Wins (v : ι → ℤ) (δ : ℝ) : Prop :=
  ∃ t : ℝ, ∀ i, δ ≤ ‖(((v i : ℝ) * t) : UnitAddCircle)‖

/-- Absence of repeated absolute values and zeros. -/
def Separated (v : ι → ℤ) : Prop :=
  (∀ i, v i ≠ 0) ∧ Function.Injective (fun i => |v i|)

/-- No signed relation on three distinct coordinates. Signs are independently chosen. -/
def NoTriple (v : ι → ℤ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∀ a b c : ℤ, |a| = 1 → |b| = 1 → |c| = 1 →
      a * v i + b * v j + c * v k ≠ 0

/-- Absolute values form the first eight multiples of a positive integer;
repetitions do not affect this definition. -/
def Consecutive (v : ι → ℤ) : Prop :=
  ∃ d : ℤ, 0 < d ∧
    (∀ i, ∃ a : ℤ, 1 ≤ a ∧ a ≤ 8 ∧ |v i| = a * d) ∧
    (∀ a : ℤ, 1 ≤ a → a ≤ 8 → ∃ i, |v i| = a * d)

/-- A nonzero two-by-two minor. -/
def Independent (v z : ι → ℤ) : Prop :=
  ∃ i j, v i * z j ≠ v j * z i

def Merge (u : ι → ℤ) : Prop :=
  (∀ i, u i ≠ 0) ∧ ¬ Function.Injective (fun i => |u i|)

/-- Every rational two-plane containing v provides simultaneous clearance δ. -/
def PlaneBound (v : ι → ℤ) (δ : ℝ) : Prop :=
  ∀ z : ι → ℤ, Independent v z →
    ∃ a b : ℝ, ∀ i, δ ≤ ‖(((v i : ℝ) * a + (z i : ℝ) * b) : UnitAddCircle)‖

/-- An integer vector has no common divisor > 1. -/
def Primitive (v : ι → ℤ) : Prop :=
  ∀ d : ℤ, (∀ i, d ∣ v i) → d ∣ 1

end Nine
