import Nine.Compute.Program

/-! A second implementation of matrix access. Storing rows as array entries
avoids rebuilding the complete matrix at every lookup in the compiled search. -/

namespace Nine.Search

def asArray (w : Nat) (f : Nat → Nat → Bool) : Array Nat :=
  Array.ofFn fun i : Fin w => bitsFor (f i.val) w

def readRow (a : Array Nat) (i : Nat) := a[i]?.getD 0

def cachedPair (k p b : Nat) (g : Matrix) (check : List Nat → Bool) : Bool :=
  if compatible p b b 1 then
    let a := asArray (width p) (compatible p b)
    let adj := readRow a
    cover g adj (width p) check (k-2) (Nat.land (g b) (g 1)) (start p b adj) [b,1]
  else true

def cachedWith (k p : Nat) (check : List Nat → Bool) : Bool :=
  let a := asArray (width p) (pass (numer k * p) (denom k) p)
  let g := readRow a
  Nat.blt 0 k && Nat.blt 0 p && unitsOK p && pass (numer k * p) (denom k) p (p/2) 1 &&
  (List.range (p/2-1)).all fun i => cachedPair k p (i+2) g check

def cachedJob (k p : Nat) : Bool :=
  Nat.blt 1 p && (Nat.ble (numer k * p) (denom k) || cachedWith k p (liftCheck k p))

end Nine.Search
