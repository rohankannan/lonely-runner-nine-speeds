import Nine.Compute.Program
import Nine.Definitions.Sieve
import Mathlib.Data.List.OfFn

/-! Semantic interface for a checker acting on unordered rows. -/

namespace Nine.Search

/-- Some divisor of m supplies a witness of the arithmetic disjunction. -/
def Killed {k : ℕ} (x : Fin k → ℕ) (m : ℕ) : Prop :=
  ∃ q, q ∣ m ∧ 0 < q ∧ ClosedBranch x q

theorem Killed.mono {k m n : ℕ} {x : Fin k → ℕ} (h : Killed x m) (hm : m ∣ n) :
    Killed x n := by
  obtain ⟨q,hq,hpos,hbr⟩ := h
  exact ⟨q,hq.trans hm,hpos,hbr⟩

/-- The row is a permutation of unsigned residues after multiplication by a unit. -/
def Represents {k : ℕ} (x : Fin k → ℕ) (m : ℕ) (row : List ℕ) : Prop :=
  ∃ u : ℕ, Nat.Coprime u m ∧ row.Perm (List.ofFn (foldedRow x m u))

/-- A row-level terminal test has to imply this proposition. -/
def Rejects (k m : ℕ) (row : List ℕ) : Prop :=
  ∀ x : Fin k → ℕ, Represents x m row → Killed x m

/-- Full residue assumptions which pass unchanged to every search node. -/
structure Input {k : ℕ} (p : ℕ) (x : Fin k → ℕ) : Prop where
  bounded : ∀ i, x i < top p
  nonzero : ∀ i, ¬ p ∣ x i
  hasOdd : ∃ i, ¬ 2 ∣ x i

/-- Every admissible lift of this row can be discharged by the final level. -/
def Safe (k p m : ℕ) (row : List ℕ) : Prop :=
  ∀ x : Fin k → ℕ, Input p x → Represents x m row → Killed x (top p)

theorem Rejects.safe {k p m : ℕ} {row : List ℕ} (h : Rejects k m row)
    (hd : m ∣ top p) : Safe k p m row :=
  fun x _ hr => (h x hr).mono hd

end Nine.Search
