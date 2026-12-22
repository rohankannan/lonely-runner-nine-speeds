import Nine.Compute.Program

/-! Projective row normalization at the prime level. -/

namespace Nine.Search

/-- A four-bit counter for each folded residue. For the search lengths
(up to nine) one row cannot carry into a neighboring counter. -/
def score : List Nat → Nat
  | [] => 0
  | y::ys => Nat.add (Nat.shiftLeft 1 (Nat.mul 4 y)) (score ys)

/-- Specialize the folded distance to primitive natural-number operations. -/
def scoreFold (p a : Nat) : Nat :=
  let t := Nat.mod a p
  if Nat.ble (Nat.add t t) p then t else Nat.sub p t

/-- The same score after scaling, without building a new list. -/
def scaledScore (p u : Nat) : List Nat → Nat
  | [] => 0
  | y::ys =>
    Nat.add (Nat.shiftLeft 1 (Nat.mul 4 (scoreFold p (Nat.mul y u)))) (scaledScore p u ys)

/-- A bit per distinct residue for constant-time membership checks. -/
def rowBits : List Nat → Nat
  | [] => 0
  | y::ys => Nat.lor (Nat.shiftLeft 1 y) (rowBits ys)

/-- Match on the candidate to expose a numeral before looking up its inverse.
The rescaling can contain b only if the row contains the folded product b*y. -/
def skipAt (p b bits base : Nat) (r : List Nat) : Nat → Bool
  | 0 => false
  | 1 => false
  | y+2 =>
    let z := scoreFold p (Nat.mul b (y+2))
    Nat.blt 0 (Nat.land 1 (Nat.shiftRight bits z)) &&
      Nat.blt (scaledScore p (reciprocal p (y+2)) r) base

def skip (p b : Nat) (r : List Nat) : Bool :=
  r.any (skipAt p b (rowBits r) (score r) r)

end Nine.Search
