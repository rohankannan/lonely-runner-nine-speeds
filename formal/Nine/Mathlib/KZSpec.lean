import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Fintype.BigOperators

/-! Rational Gram–Schmidt data for an integral basis with prescribed first row. -/

namespace Nine.KZ

/-- The length parameters are squared Euclidean lengths. The row v precedes
all rows of w in the orthogonalization. -/
structure Spec {d : ℕ} (v : Fin (d + 1) → ℤ)
    (w : Fin d → Fin (d + 1) → ℤ) (u : Fin d → Fin (d + 1) → ℚ)
    (l : Fin d → ℚ) : Prop where
  indep : ∀ a : ℚ, ∀ b : Fin d → ℚ,
    (∀ i, a * (v i : ℚ) + ∑ j, b j * (w j i : ℚ) = 0) → a = 0 ∧ ∀ j, b j = 0
  len : ∀ j, l j = ∑ i, (u j i) ^ 2
  pos : ∀ j, 0 < l j
  prod : (∑ i, (v i : ℚ) ^ 2) * (∏ j, l j) = 1
  ratio : ∀ j k : Fin d, k.val = j.val + 1 → 3 * l j ≤ 4 * l k
  orth : ∀ j k, j ≠ k → (∑ i, u j i * u k i) = 0
  orth_v : ∀ j, (∑ i, u j i * (v i : ℚ)) = 0
  tri : ∀ j, ∃ (c : ℚ) (b : Fin d → ℚ), ∀ i,
    (w j i : ℚ) = u j i + c * (v i : ℚ) +
      ∑ k ∈ Finset.univ.filter (fun k => k < j), b k * u k i

end Nine.KZ
