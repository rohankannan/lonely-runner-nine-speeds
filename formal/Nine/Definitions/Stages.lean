import Nine.Compute.Parameters
import Nine.Definitions.Geometry

/-! Parameters of the induction used in the prime sieve. -/

namespace Nine

noncomputable def goal (k : ℕ) : ℝ := (numer k : ℝ) / denom k

/-- The extra requirement on the rational plane through the speeds. -/
noncomputable def planeGoal (k : ℕ) : ℝ := goal k + 1 / (2 * (scale k : ℝ))

/-- The two distinct exceptions are handled in their respective rows. -/
structure Eligible {k : ℕ} (v : Fin k → ℤ) : Prop where
  pos : ∀ i, 0 < v i
  inj : Function.Injective v
  eight : k = 8 → ¬ Consecutive v
  nine : k = 9 → NoTriple v

def Stage (k : ℕ) : Prop :=
  ∀ v : Fin k → ℤ, Eligible v → Wins v (goal k)

def Earlier (k : ℕ) : Prop := ∀ j : ℕ, 0 < j → j < k → Stage j

def MergeNine : Prop := ∀ v z : Fin 9 → ℤ, Separated v → NoTriple v → Independent v z →
  ∃ a b : ℤ, Merge (fun i => a * v i + b * z i) ∧
    ¬ Consecutive (fun i => a * v i + b * z i)

end Nine
