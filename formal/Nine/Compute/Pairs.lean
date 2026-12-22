import Nine.Compute.Program
import Nine.Compute.Fields

/-! Two final slots encoded as w rows of w bits, in row-major order. -/

namespace Nine.Search

/-- The low w−1 bits are repeated at stride w−1 and sampled at stride w.
The last bit starts the final row. All higher bits are ignored. -/
def pairSpread (w z : Nat) : Nat :=
  let d := Nat.sub w 1
  let low := Nat.land (Packed.broadcast d d z) (Packed.ones w d)
  let high := Nat.shiftLeft (Nat.land (Nat.shiftRight z d) 1) (Nat.mul w d)
  Nat.lor low high

/-- Cartesian product of the two masked sets of slots. -/
def pairBlock (w first second : Nat) : Nat :=
  Nat.mul (pairSpread w first) (Nat.land second (full w))

/-- Force the time index before using it in the lookup. This lets reductions
for different paths reuse the same block at a concrete time. -/
def pairAt (w : Nat) (g : Matrix) (j : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) j
    (pairBlock w (g 0) (g 0))
    (fun k => pairBlock w (g (Nat.succ k)) (g (Nat.succ k)))

/-- Keep unresolved pairs. Exhausted fuel or an invalid choice returns the
current mask unchanged. A zero result excludes every initially live pair.
Use primitive recursors to reduce kernel work. The pick is checked by
shifting right before toggling the corresponding bit. -/
def finalPairsFrom (w : Nat) (g : Matrix) (pick : Nat → Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ live => live)
    (fun _ go times live =>
      Bool.casesOn (motive := fun _ => Nat) (Nat.beq live 0)
        (Bool.casesOn (motive := fun _ => Nat) (Nat.beq times 0)
          (let j := pick times
           Bool.casesOn (motive := fun _ => Nat) (Nat.beq (Nat.land (Nat.shiftRight times j) 1) 0)
            (go (Nat.xor times (Nat.shiftLeft 1 j)) (eraseBits live (pairAt w g j))) live) live) 0)

def finalPairs (w : Nat) (g : Matrix) (pick : Nat → Nat) (fuel times : Nat) : Nat :=
  finalPairsFrom w g pick fuel times (full (Nat.mul w w))

def finalPairsAllowed (w : Nat) (g : Matrix) (pick : Nat → Nat)
    (fuel times allowed : Nat) : Nat :=
  finalPairsFrom w g pick fuel times (pairBlock w allowed allowed)

end Nine.Search
