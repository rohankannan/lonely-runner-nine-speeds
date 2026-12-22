/-! Fields of width `w` are packed from the least significant end.
The zero test reserves the highest bit of every field as a guard. -/

namespace Nine.Packed

def mask (w : Nat) : Nat := (1 <<< w) - 1

def ones (w n : Nat) : Nat := mask (w * n) / mask w

def top (w n : Nat) : Nat := ones w n <<< (w - 1)

def digit (w z i : Nat) : Nat := (z >>> (w * i)) &&& mask w

def broadcast (w n z : Nat) : Nat := (z &&& mask w) * ones w n

def zeros (w n z : Nat) : Nat :=
  let high := top w n
  let low := mask (w - 1) * ones w n
  (high - (z &&& low)) &&& high

def duplicate (w n a b z : Nat) : Nat :=
  (z &&& broadcast w n a) ||| ((z &&& broadcast w n b) <<< (w * n))

end Nine.Packed
