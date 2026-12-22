/-!
Thresholds and the folded distance, expressed using only natural numbers.
The arithmetic can be evaluated in a file with no analytical dependencies.
-/

namespace Nine

def numer (k : Nat) : Nat := if k = 8 then 2 else 1

def denom (k : Nat) : Nat := if k = 8 then 17 else if k = 9 then 9 else k + 1

/-- Reciprocal of the threshold for a short modular vector. -/
def scale (k : Nat) : Nat :=
  if k = 9 then 77 else if k = 8 then 68 else k * (k+1) / 2

/-- Distance from a multiple of m, in integer units. -/
def folded (m n : Nat) : Nat := min (n % m) (m - n % m)

end Nine
