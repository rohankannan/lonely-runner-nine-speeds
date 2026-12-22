import Nine.Compute.Program
import Nine.Compute.Tests
import Nine.Compute.Pick

/-! Check all binary lifts in parallel for blocks of 128 odd numerators. -/
namespace Nine.Search

/-- A block of times for an absolute coordinate. Force the argument to
make concrete rows available for reuse in other parts of the search. -/
def tmask (q h t x : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) x (Packed.tests q h 0 t)
    (fun y => Packed.tests q h y.succ t)

/-- At every step n is the number of distinct fields already in use. -/
def lines (f : Nat → Nat) (m : Nat) : List Nat → Nat → Nat → Nat
  | [], _, z => z
  | a::r, n, z =>
    lines f m r (Nat.mul 2 n) (Packed.duplicate 129 n (f a) (f (Nat.sub m a)) z)

def block (fixed : Bool) (m h t : Nat) (r : List Nat) : Nat :=
  let f := tmask (Nat.mul 2 m) h t
  let z := if fixed then f 1 else Packed.mask 128
  lines f m r 1 z

def filtered (fixed : Bool) (m h n : Nat) (r : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | fuel+1, t, a =>
    if a == 0 then 0 else
      let bad := Packed.zeros 129 n (block fixed m h t r)
      filtered fixed m h n r fuel (Nat.add t 256) (Nat.land a bad)

/-- Visit only the lifts still missing an explicit time. -/
def fieldAll : Nat → Nat → (Nat → Bool) → Bool
  | 0, a, _ => a == 0
  | fuel+1, a, check =>
    if a == 0 then true else
      let i := pickField a
      check i && fieldAll fuel (dropBit a (Nat.add (Nat.mul 129 i) 128)) check

def threshold (k q : Nat) := (numer k * q + (denom k - 1)) / denom k

def scan (fixed : Bool) (k m : Nat) (r : List Nat) (check : List Nat → Bool) : Bool :=
  let n := 2 ^ r.length
  let h := threshold k (2*m)
  let t := if fixed then Nat.lor h 1 else 1
  let a := filtered fixed m h n r ((m+256-t)/256) t (Packed.top 129 n)
  Nat.blt 0 h && Nat.ble (2*h) (2*m) && Nat.ble (numer k * (2*m)) (h * denom k) &&
    fieldAll n a (fun j => check (header fixed (child m r j)))

def fastDescend (k : Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, m, d, row => shiftCheck k d row || smallCheck k m row
  | fuel+1, m, d, row =>
    shiftCheck k d row || smallCheck k m row ||
      (row == 1::row.tail) && scan true k m row.tail (fastDescend k fuel (2*m) (2*d))

def fastLift (k p : Nat) (r : List Nat) : Bool :=
  let ready := fun row => shiftCheck k 2 row ||
    withNormalized (2*p) row (fastDescend k 15 (2*p) 2)
  (List.range (p / scale k)).any (fun i => shortAt k p (i+1) r) || scan false k p r ready

end Nine.Search
