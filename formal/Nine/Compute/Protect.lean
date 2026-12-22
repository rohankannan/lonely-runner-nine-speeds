import Nine.Compute.Program

/-! In a difficult lift, eight very small residues can be protected
while the remaining coordinate is moved. -/
namespace Nine.Search

def protectSmall (m : Nat) (row : List Nat) : Bool :=
  match row.filter (Nat.blt 8) with
  | [y] => Nat.ble m (Nat.mul (Nat.mul 9 (Nat.div m 1224)) y)
  | _ => false

def protect (m : Nat) (row : List Nat) : Bool :=
  Nat.ble 1224 m && (protectSmall m row ||
    row.any fun y => protectSmall m (rescale m (inverse m y) row))

end Nine.Search
