import Nine.Compute.Parameters

/-! Executable definitions of the sieve. The corresponding soundness
lemmas are split by topic under Nine.Search. -/

namespace Nine.Search

def bitAll : Nat → Nat → (Nat → Bool) → Bool
  | 0, bits, _ => bits == 0
  | fuel+1, bits, check =>
    if bits == 0 then true else
      let i := Nat.log2 bits
      check i && bitAll fuel (Nat.xor bits (Nat.shiftLeft 1 i)) check

def eraseBits (mask success : Nat) := Nat.xor mask (Nat.land mask success)

def full (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1

def bitsFor (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => let tail := bitsFor f n
           if f n then Nat.lor tail (Nat.shiftLeft 1 n) else tail

def pack (w : Nat) (f : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (pack w f n) (Nat.shiftLeft (bitsFor (f n) w) (n*w))

/-- Extract the bit set in slot i. -/
def slot (w data i : Nat) := Nat.land (Nat.shiftRight data (Nat.mul i w)) (full w)

/-- Removing a selected branch from the pool leaves each other value unchanged. -/
def dropBit (mask i : Nat) : Nat := eraseBits mask (Nat.shiftLeft 1 i)

/-- A witness set meets viable. Try each possible first member and pass the
remaining allowed set to that branch, retaining the selected value for repeats. -/
def choices : Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | 0, _, viable, _ => viable == 0
  | fuel+1, allowed, viable, check =>
    if viable == 0 then true else
      let i := Nat.log2 viable
      check i allowed && choices fuel (dropBit allowed i) (dropBit viable i) check

/-- Bit i decides which of the two possible lifts is taken at position i. -/
def child (m : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | a::as, j => (if j % 2 = 0 then a else m-a) :: child m as (j/2)

def pass (a b m t x : Nat) : Bool :=
  Nat.ble a (Nat.mul (folded m (Nat.mul x t)) b)

/-- Low and high choices have adjacent bit blocks of length stride. -/
def passing (a b m t : Nat) : List Nat → Nat → Nat
  | [], _ => 1
  | x::xs, stride =>
    let tail := passing a b m t xs (2 * stride)
    let low := if pass a b (2*m) t x then tail else 0
    let high := if pass a b (2*m) t (m-x) then Nat.shiftLeft tail stride else 0
    Nat.lor low high

/-- Optionally reserve a leading residue of 1, tested separately. -/
def header (fixed : Bool) (r : List Nat) : List Nat :=
  if fixed then 1::r else r

def witnessMask (fixed : Bool) (a b m t : Nat) (r : List Nat) : Nat :=
  if fixed && !(pass a b (2*m) t 1) then 0 else passing a b m t r 1

/-- Test odd times in the next grid until none of the chosen bits remain. -/
def screen (fixed : Bool) (a b m : Nat) (r : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, mask => mask
  | fuel+1, t, mask =>
    if mask == 0 then 0 else
      screen fixed a b m r fuel (t+2) (eraseBits mask (witnessMask fixed a b m t r))

def loss (k d a : Nat) : Nat :=
  let g := Nat.gcd d a
  if g == d then 0 else g * ((2 * numer k * d + (denom k * g - 1)) / (denom k * g))

def shiftCheck (k d : Nat) (row : List Nat) : Bool :=
  Nat.blt (row.map (loss k d)).sum d

def shortTriple (z : List Nat) : Bool :=
  z.any fun a => decide (0 < a) &&
    z.any fun b => decide (a < b) && z.contains (a + b)

def shortEight (z : List Nat) : Bool :=
  z.any fun a => decide (0 < a) &&
    ((List.range 8).all (fun r => z.contains ((r + 1) * a)) &&
      z.all fun b => (List.range 8).any fun r => b == (r + 1) * a)

def shortExcluded (k : Nat) (z : List Nat) : Bool :=
  z.contains 0 || (decide (¬ z.Nodup) ||
    (((k == 9) && shortTriple z) || ((k == 8) && shortEight z)))

def shortTime (k : Nat) (z : List Nat) : Bool :=
  let a := numer k
  let b := denom k
  z.any fun x =>
    let q := b * x
    let target := a * q
    decide (0 < q) && (List.range x).any fun j =>
      let t := a + b * j
      decide (t < q) && z.all fun y =>
        decide (target ≤ folded q (y * t) * b)

/-- Stop at the first oversized coordinate. Only a short nonzero vector
needs exclusion tests or a search over entering endpoints. -/
def shortAt (k m s : Nat) (row : List Nat) : Bool :=
  let f := fun x : Nat => folded m (x * s)
  let bound := m / scale k
  row.all (fun x => decide (f x ≤ bound)) &&
    (let z := row.map f
     z.any (fun x => x != 0) && (shortExcluded k z || shortTime k z))

/-- Proposed inverse via the extended Euclidean recurrence modulo m.
Callers explicitly check the result, so a fuel limit cannot cause false acceptance. -/
def inverseAux (m : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | n+1, a, b, x, y =>
      if b == 0 then x else
        inverseAux m n b (a % b) y ((x + m - (a / b * y % m)) % m)

def inverse (m a : Nat) := inverseAux m 40 m a 0 1

/-- Multiplying the representative by a unit preserves the represented class. -/
def rescale (m s : Nat) (r : List Nat) := r.map fun a => folded m (a*s)

/-- Use a proposed invertible scalar to put some odd residue first. -/
def normalizer (m : Nat) (r : List Nat) : Nat :=
  let a := (r.find? fun z => z % 2 == 1).getD 1
  inverse m a

def withNormalized (m : Nat) (r : List Nat) (check : List Nat → Bool) : Bool :=
  let u := normalizer m r
  let zs := rescale m u r
  (Nat.gcd u m == 1) && zs.contains 1 && check (1 :: zs.erase 1)

/-- Odd numerators through m/scale. A shorter successful search suffices. -/
def smallCheck (k m : Nat) (r : List Nat) : Bool :=
  (List.range ((m / scale k + 1)/2)).any fun i => shortAt k m (2*i+1) r

/-- First try to discharge many lifts at once, then inspect the remaining bits. -/
def branch (fixed : Bool) (k m : Nat) (r : List Nat) (check : List Nat → Bool) : Bool :=
  let n := 2 ^ r.length
  let mask := screen fixed (numer k * (2*m)) (denom k) m r ((m+1)/2) 1 (full n)
  bitAll n mask fun j => check (header fixed (child m r j))

/-- Soundness only needs a successful check. A failed normalization is rejected. -/
def descend (k : Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, m, d, row => shiftCheck k d row || smallCheck k m row
  | fuel+1, m, d, row =>
    shiftCheck k d row || smallCheck k m row ||
      (row == 1::row.tail) && branch true k m row.tail (descend k fuel (2*m) (2*d))

def liftCheck (k p : Nat) (r : List Nat) : Bool :=
  let ready := fun row => shiftCheck k 2 row ||
    withNormalized (2*p) row (descend k 15 (2*p) 2)
  (List.range (p / scale k)).any (fun i => shortAt k p (i+1) r) || branch false k p r ready

def width (p : Nat) := p/2+1

def reciprocal (p y : Nat) := inverse p y

def unitsOK (p : Nat) : Bool :=
  (List.range (p/2)).all fun j =>
    let y := j+1
    let s := reciprocal p y
    (s.gcd p == 1) && (folded p (y*s) == 1)

def ratioOK (p b y z : Nat) : Bool :=
  let q := folded p (z * reciprocal p y)
  Nat.ble q 1 || Nat.ble b q

def compatible (p b y z : Nat) : Bool :=
  ratioOK p b y z && ratioOK p b z y

abbrev Matrix := Nat → Nat

/-- Filter the final slot by intersecting the sets of possible obstructors. -/
def lastSlot (g : Matrix) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | n+1, t, a => if a == 0 || t == 0 then a else
      let j := Nat.log2 t
      lastSlot g n (dropBit t j) (eraseBits a (g j))

/-- Candidate entries for the next position. With no tests left, all compatible
entries are possible, including repeats. -/
def options (g : Matrix) (times allowed : Nat) :=
  if times == 0 then allowed else eraseBits allowed (g times.log2)

def cover (g adj : Matrix) (fuel : Nat) (check : List Nat → Bool) :
    Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, s => check s
  | 1, t, a, s => bitAll fuel (lastSlot g fuel t a) fun i => check (i::s)
  | n+2, t, a, s =>
      choices fuel a (options g t a) fun i a' =>
        cover g adj fuel check (n+1) (Nat.land t (g i)) (Nat.land a' (adj i)) (i::s)

/-- Symmetric grid of acceptable tests, stored in one natural number. -/
def matrix (w : Nat) (f : Nat → Nat → Bool) : Matrix :=
  slot w (pack w f w)

def grid (k p : Nat) :=
  matrix (width p) (pass (numer k * p) (denom k) p)

def neighbors (p b : Nat) := matrix (width p) (compatible p b)

def start (p b : Nat) (adj : Matrix) :=
  Nat.land (Nat.land (adj b) (adj 1)) (Nat.sub (Nat.shiftLeft 1 (width p)) 2)

def pairCheck (k p b : Nat) (g : Matrix) (check : List Nat → Bool) : Bool :=
  if compatible p b b 1 then
    let adj := neighbors p b
    cover g adj (width p) check (k-2) (Nat.land (g b) (g 1)) (start p b adj) [b,1]
  else true

def primeCheckWith (k p : Nat) (check : List Nat → Bool) : Bool :=
  let g := grid k p
  Nat.blt 0 k && Nat.blt 0 p && unitsOK p && pass (numer k * p) (denom k) p (p/2) 1 &&
  (List.range (p/2-1)).all fun i => pairCheck k p (i+2) g check

def primeCheck (k p : Nat) := primeCheckWith k p (liftCheck k p)

def job (k p : Nat) : Bool :=
  Nat.blt 1 p && (Nat.ble (numer k * p) (denom k) || primeCheck k p)

def batch (k : Nat) (ps : List Nat) : Bool := ps.all (job k)

end Nine.Search
