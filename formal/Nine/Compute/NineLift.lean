import Nine.Compute.NineStep
import Nine.Compute.FirstRow

namespace Nine.Search

/-- Check the first even lift before continuing with a fixed leading one. -/
def nineReady (p : Nat) (r : List Nat) : Bool :=
  firstRow (Nat.mul 2 p) r (nineStep 15 (Nat.mul 2 p) 2)

/-- The first prime-to-even sweep treats all nine bits symmetrically. -/
def nineLift (p : Nat) (r : List Nat) : Bool :=
  coreScan false 9 p r (nineReady p)

end Nine.Search
