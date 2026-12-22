import Nine.Compute.Pairs
import Nine.Compute.Score
import Nine.Compute.Screen

/-! A bounded search with packed tails. All hints in the search are
checked, including the chosen numerator for an obstruction. -/
namespace Nine.Search

def chooseBit (t : Nat) : Bool := Nat.blt 0 (Nat.land (Nat.shiftRight t (pick t)) 1)

def visit (check : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun a => Nat.beq a 0)
    (fun _ go a => Bool.casesOn (motive := fun _ => Bool) (Nat.beq a 0)
      (let i := pick a
       check i && go (dropBit a i)) true)

def branchAt (check : Nat → Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ viable => Nat.beq viable 0)
    (fun _ go allowed viable => Bool.casesOn (motive := fun _ => Bool) (Nat.beq viable 0)
      (let i := pick viable
       check i allowed && go (dropBit allowed i) (dropBit viable i)) true)

def last (g : Matrix) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ a => a)
    (fun _ go t a => Bool.casesOn (motive := fun _ => Nat) (Nat.beq a 0)
      (Bool.casesOn (motive := fun _ => Nat) (chooseBit t) a
        (go (dropBit t (pick t)) (eraseBits a (g (pick t))))) 0)

def opts (g : Matrix) (t a : Nat) : Nat :=
  Bool.casesOn (motive := fun _ => Nat) (chooseBit t) a (eraseBits a (g (pick t)))

def prunePair (w : Nat) (g : Matrix) (t a : Nat) : Bool :=
  Nat.beq (finalPairsAllowed w g pick w t a) 0

def fastCover (g adj : Matrix) (w : Nat) (check : List Nat → Bool) :
    Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, s => check s
  | 1, t, a, s => visit (fun i => check (i::s)) w (last g w t a)
  | n+2, t, a, s =>
      (Nat.beq n 0 && prunePair w g t a) ||
      branchAt (fun i a' =>
        fastCover g adj w check (n+1) (Nat.land t (g i)) (Nat.land a' (adj i)) (i::s))
        w a (opts g t a)

def finishRow (k p b : Nat) (s : List Nat) : Bool :=
  skip p b s || fastLift k p s

def fastPair (k p b : Nat) (g : Matrix) : Bool :=
  if compatible p b b 1 then
    let adj := neighbors p b
    fastCover g adj (width p) (finishRow k p b) (k-2)
      (Nat.land (g b) (g 1)) (start p b adj) [b,1]
  else true

def fastInitial (k p : Nat) : Bool :=
  Nat.blt 0 k && Nat.blt 0 p && unitsOK p && pass (numer k * p) (denom k) p (p/2) 1

def fastPrime (k p : Nat) : Bool :=
  fastInitial k p && (List.range (p/2-1)).all fun i => fastPair k p (i+2) (grid k p)

def fastJob (k p : Nat) : Bool :=
  Nat.blt 1 p && (Nat.ble (numer k * p) (denom k) || fastPrime k p)

end Nine.Search
