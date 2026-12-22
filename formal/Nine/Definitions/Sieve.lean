import Nine.Definitions.Stages
import Nine.Helpers.Shift
import Nine.Data.Moduli

/-!
The finite obstruction test. Integer arithmetic is sufficient throughout.
This specification leaves the order of testing and the search algorithm free.
-/

namespace Nine

/-- Coordinates at numerator s, in integer units. -/
def foldedRow {k : ℕ} (x : Fin k → ℕ) (m s : ℕ) : Fin k → ℕ :=
  fun i => folded m (x i * s)

/-- All coordinates pass the closed clearance test at numerator s. -/
def Clears {k : ℕ} (x : Fin k → ℕ) (m s : ℕ) : Prop :=
  ∀ i, numer k * m ≤ foldedRow x m s i * denom k

/-- Elementary integer reasons why a vector of absolute values can be discarded.
For k = 8 we need no improvement over 1/9 on a consecutive row. -/
def Excluded {k : ℕ} (y : Fin k → ℕ) : Prop :=
  (∃ i, y i = 0) ∨
  (∃ i j, i ≠ j ∧ y i = y j) ∨
  (k = 9 ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ y i + y j = y l) ∨
  (k = 8 ∧ ∃ j, 0 < y j ∧
    (∀ i, ∃ r : Fin 8, y i = (r.val + 1) * y j) ∧
    (∀ r : Fin 8, ∃ i, y i = (r.val + 1) * y j))

/-- A short row can be settled by an exclusion or an explicit rational time. -/
def Settled {k : ℕ} (y : Fin k → ℕ) (m : ℕ) : Prop :=
  Excluded y ∨ ∃ q ≤ denom k * m, 0 < q ∧ ∃ a < q, Clears y q a

/-- At numerator s, j steps can move coordinate i by at least 1/9 in
total while every other coordinate moves by at most 1/153 in total. -/
def GapShift {k : ℕ} (x : Fin k → ℕ) (m : ℕ) : Prop :=
  ∃ s < m, ∃ i : Fin k, ∃ j : ℕ,
    m ≤ 9 * j * foldedRow x m s i ∧
    ∀ r, r ≠ i → 153 * j * foldedRow x m s r ≤ m

/-- A branch may end at any divisor of the final modulus. The four alternatives
are a time, a counting shift, a short vector and a protected shift. -/
def ClosedBranch {k : ℕ} (x : Fin k → ℕ) (m : ℕ) : Prop :=
  (∃ s < m, Clears x m s) ∨
  (1 < m ∧ (∑ i, shiftCost (numer k) (denom k) m (x i)) < m) ∨
  (∃ s < m, (∃ i, foldedRow x m s i ≠ 0) ∧
    (∀ i, foldedRow x m s i * scale k ≤ m) ∧ Settled (foldedRow x m s) m) ∨
  (k = 9 ∧ GapShift x m)

def top (p : ℕ) : ℕ := p * 2^16

/-- All quantifiers here and in the component tests have finite ranges. -/
def Exhausted (k p : ℕ) : Prop :=
  ∀ x : Fin k → ℕ, (∀ i, x i < top p) → (∀ i, ¬ p ∣ x i) →
    (∃ i, ¬ 2 ∣ x i) →
      ∃ m, m ∣ top p ∧ 0 < m ∧ ClosedBranch x m

def Sieve : Prop := ∀ k : ℕ, 3 ≤ k → k ≤ 9 → ∀ p ∈ moduli k, Exhausted k p

end Nine
