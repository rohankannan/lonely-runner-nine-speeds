import Nine.Compute.CoreScan
import Nine.Compute.Protect
import Nine.Compute.Score

/-! The deeper dyadic lifts for nine speeds. The first 2-shift is
handled separately at the normalization step. -/
namespace Nine.Search

/-- A cheap preliminary rejection of oversized multipliers. The full
test is repeated on any candidate passing the preliminary test. -/
def trySmall (m s : Nat) (row : List Nat) : Bool :=
  row.all (fun x => Nat.ble (scoreFold m (Nat.mul x s)) (Nat.div m 77)) &&
  shortAt 9 m s row

def others (m : Nat) (row : List Nat) : Bool :=
  (List.range (Nat.div (Nat.sub (Nat.div m 77) 1) 2)).any fun n =>
    trySmall m (Nat.add 3 (Nat.mul 2 n)) row

def nineStop (m d : Nat) (row : List Nat) : Bool :=
  (Nat.blt 2 d && shiftCheck 9 d row) ||
    (Nat.ble 616 m && (trySmall m 1 row || protect m row || others m row))

def fixOne (row : List Nat) (check : List Nat → Bool) : Bool :=
  List.casesOn (motive := fun _ => Bool) row false fun x r => Nat.beq x 1 && check r

def nineStep : Nat → Nat → Nat → List Nat → Bool
  | 0, m, d, r => nineStop m d r
  | n+1, m, d, r => nineStop m d r ||
      fixOne r fun s => coreScan true 9 m s (nineStep n (Nat.mul 2 m) (Nat.mul 2 d))

end Nine.Search
