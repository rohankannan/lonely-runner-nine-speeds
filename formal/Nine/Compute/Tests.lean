import Nine.Compute.Fields

/-! Evaluate 128 times with step two in fields of width 129. -/

namespace Nine.Packed

/-- The 128 fields hold the even offsets from 0 to 254. -/
def strideOffsets : Nat :=
  ((254 <<< (129 * 128)) + 2 - 2 * ones 129 128) / mask 129

/-- Rounding the scaled reciprocal upwards makes the integer quotient exact
for all fields that pass the guard in `tests`. -/
def reciprocal (q : Nat) : Nat := ((1 <<< 92) + q - 1) / q

/-- Keep a positive multiple of the Mersenne modulus as the full mask. -/
def gather (y : Nat) : Nat :=
  if y = 0 then 0 else (y - 1) % mask 128 + 1

/-- Bit i tests whether the residue at time t + 2i lies in [h, q-h].
Larger inputs and unnormalised speeds conservatively produce no witnesses. -/
def tests (q h x t : Nat) : Nat :=
  if q < 2 ^ 27 ∧ x < q ∧ t < 2 ^ 27 then
    let j := ones 129 128
    let a := x * (t * j + strideOffsets)
    let u := reciprocal q
    let d₁ := (a + (q - h) * j) * u
    let d₂ := (a + (h - 1) * j) * u
    gather (((d₁ ^^^ d₂) >>> 92) &&& j)
  else 0

end Nine.Packed
