import Nine.Compute.Fast

/-!
If two slots remain, only a common good time excludes a pair. At k = 4
and p = 13 the entries 3 and 4 each have a good time after fixing 1 and 2.
The two sets of times are disjoint. Both searches have to keep this pair.
-/
namespace PairPruning

open Nine.Search

def g := grid 4 13
def t := Nat.land (g 1) (g 2)
def adj := neighbors 13 2
def pool := start 13 2 adj

example : t = 56 := by decide +kernel
example : Nat.land t (g 3) = 8 := by decide +kernel
example : Nat.land t (g 4) = 48 := by decide +kernel
example : Nat.land (Nat.land t (g 3)) (g 4) = 0 := by decide +kernel
example : (finalPairsAllowed 7 g pick 7 t pool).testBit (3*7+4) = true := by decide +kernel
example : (finalPairsAllowed 7 g pick 7 t pool).testBit (4*7+3) = true := by decide +kernel

/-- A deliberately failing callback detects visits to the specified completion. -/
def rejectPair (row : List Nat) : Bool := !(row.contains 3 && row.contains 4)

example : cover g adj 7 rejectPair 2 t pool [2,1] = false := by decide +kernel
example : fastCover g adj 7 rejectPair 2 t pool [2,1] = false := by decide +kernel

end PairPruning
