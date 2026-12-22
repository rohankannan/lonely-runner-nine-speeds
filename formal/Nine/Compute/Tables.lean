import Nine.Compute.Pairs
import Nine.Compute.Tests

/-! Packed grid and compatibility tables with one bit for each pair. -/

namespace Nine.Search

/-- Use the even times in modulus 2p to get all consecutive times in modulus p. -/
def tableRow (p h x : Nat) : Nat :=
  Nat.land (Packed.tests (Nat.mul 2 p) (Nat.mul 2 h) (Nat.mod x p) 0) (full (width p))

def tableRows (w : Nat) (row : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i prev =>
    Nat.lor prev (Nat.shiftLeft (row i) (Nat.mul i w)))

/-- The scalar fallback allows arbitrary widths and thresholds. -/
def gridData (k p : Nat) : Nat :=
  let w := width p
  let a := numer k * p
  let d := denom k
  let h := (a + (d - 1)) / d
  if 0 < h ∧ 2*h ≤ p ∧ p < 256 then
    tableRows w (tableRow p h) w
  else pack w (pass a d p) w

/-- Mark the directed edges with folded quotient in [2,b). -/
def badRatioRow (p b y : Nat) : Nat :=
  let u := reciprocal p y
  eraseBits (tableRow p 2 u) (tableRow p b u)

/-- A directed row is also spread into the corresponding column. -/
def symmetricRows (w : Nat) (row : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i prev =>
    let r := row i
    let line := Nat.shiftLeft r (Nat.mul i w)
    let column := Nat.shiftLeft (pairSpread w r) i
    Nat.lor prev (Nat.lor line column))

def neighborData (p b : Nat) : Nat :=
  let w := width p
  if b ≤ 2 then full (Nat.mul w w)
  else if 2*b ≤ p ∧ p < 256 then
    eraseBits (full (Nat.mul w w)) (symmetricRows w (badRatioRow p b) w)
  else pack w (compatible p b) w

/-- For each positive i, mark (i,fold(b*i)) and its reflection. -/
def ratioLayer (p b : Nat) : Nat → Nat :=
  let w := width p
  Nat.rec (motive := fun _ => Nat) 0 (fun i prev =>
    let y := Nat.succ i
    let r := Nat.mod (Nat.mul b y) p
    let z := if Nat.ble (Nat.add r r) p then r else Nat.sub p r
    let line := Nat.shiftLeft 1 (Nat.add (Nat.mul y w) z)
    let column := Nat.shiftLeft 1 (Nat.add (Nat.mul z w) y)
    Nat.lor prev (Nat.lor line column))

/-- Advance a verified table at cutoff b to the next cutoff. -/
def advanceData (p b old : Nat) : Nat :=
  eraseBits old (ratioLayer p b (Nat.sub (width p) 1))

end Nine.Search
