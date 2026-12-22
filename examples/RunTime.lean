import Nine.Applications.FirstTime

/-! Run the verified rational solver for a nonempty family of positive integer
speeds. The nine-runner hypothesis is not needed to test one instance. -/

def main (args : List String) : IO UInt32 := do
  let some speeds := args.mapM String.toNat? | do
    IO.eprintln "Enter positive integers."
    return 1
  if speeds.contains 0 then
    IO.eprintln "Each speed must be positive."
    return 1
  match speeds with
  | [] =>
    IO.eprintln "Enter at least one speed."
    return 1
  | x :: xs =>
    let t := Nine.FirstTime.solve (fun i : Fin (xs.length + 1) => (x :: xs).get i)
    if t < 1 then
      IO.println s!"{t}"
    else
      IO.println "No time gives simultaneous clearance of 1/9."
    return 0
