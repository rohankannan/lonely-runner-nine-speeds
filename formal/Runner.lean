import Nine.Compute.Cached

/-! An executable cross-check. Running it adds no declarations to the proof. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [ks, ps] =>
    let some k := ks.toNat? | return 2
    let some p := ps.toNat? | return 2
    if k < 3 || k > 9 || p < 2 || p > 600 then return 2
    let result := Nine.Search.cachedJob k p
    IO.println s!"{k} {p} {result}"
    return if result then 0 else 1
  | _ =>
    IO.eprintln "Run with a stage and a modulus."
    return 2
