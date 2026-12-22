import Nine.Compute.Score

/-! The first even row in the nine-speed sieve. -/
namespace Nine.Search

/-- Look for one more odd entry, stopping when it is found. -/
def firstHasOdd : List Nat → Bool
  | [] => false
  | a::r => Nat.beq (Nat.mod a 2) 1 || firstHasOdd r

/-- Scale the untouched tail lazily. -/
def firstTail (m u : Nat) : List Nat → List Nat
  | [] => []
  | a::r => scoreFold m (Nat.mul a u) :: firstTail m u r

/-- Force the first odd residue before the inverse computation. A single
product check certifies both the unit and the leading residue. -/
def firstUnit (m a : Nat) (k : Nat → Bool) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) a false (fun b =>
    let u := inverse m b.succ
    Nat.beq (Nat.mod (Nat.mul b.succ u) m) 1 && k u)

/-- The prefix continuation holds the even entries preceding the first odd.
They are emitted in their original order after the leading 1. -/
def firstAux (m : Nat) (check : List Nat → Bool) :
    List Nat → (Nat → List Nat → List Nat) → Bool
  | [], _ => true
  | a::r, pre =>
      Bool.casesOn (motive := fun _ => Bool) (Nat.beq (Nat.mod a 2) 0)
        (Bool.casesOn (motive := fun _ => Bool) (firstHasOdd r) true
          (firstUnit m a fun u => check (1 :: pre u (firstTail m u r))))
        (firstAux m check r fun u t => pre u (scoreFold m (Nat.mul a u) :: t))

def firstRow (m : Nat) (r : List Nat) (check : List Nat → Bool) : Bool :=
  firstAux m check r (fun _ t => t)

end Nine.Search
