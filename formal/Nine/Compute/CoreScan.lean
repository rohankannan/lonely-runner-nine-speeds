import Nine.Compute.Screen

/-! Kernel-oriented version of the 129-bit scan. The dispatcher specializes
the lengths of eight- and nine-entry lifts, including those with a fixed
leading one. All other lengths use the original scan. -/

namespace Nine.Search
open Nine.Packed

def coreGather (u : Nat) : Nat :=
  Bool.casesOn (motive := fun _ => Nat) (Nat.beq u 0)
    (Nat.add (Nat.mod (Nat.sub u 1) (mask 128)) 1) 0

/-- Primitive operations expose the guards and arithmetic to kernel reduction. -/
def coreTests (q h x t : Nat) : Nat :=
  Bool.casesOn (motive := fun _ => Nat)
    (Nat.blt q 134217728 && Nat.blt x q && Nat.blt t 134217728)
    0
    (let j := ones 129 128
     let a := Nat.mul x (Nat.add (Nat.mul t j) strideOffsets)
     let u := Packed.reciprocal q
     let d₁ := Nat.mul (Nat.add a (Nat.mul (Nat.sub q h) j)) u
     let d₂ := Nat.mul (Nat.add a (Nat.mul (Nat.sub h 1) j)) u
     coreGather (Nat.land (Nat.shiftRight (Nat.xor d₁ d₂) 92) j))

/-- Each test already fits into 128 bits, so replication needs no masking. -/
def coreExpand (m h t n x z : Nat) : Nat :=
  let a := Nat.mul (coreTests (Nat.mul 2 m) h x t) (ones 129 n)
  let b := Nat.mul (coreTests (Nat.mul 2 m) h (Nat.sub m x) t) (ones 129 n)
  Nat.lor (Nat.land z a) (Nat.shiftLeft (Nat.land z b) (Nat.mul 129 n))

/-- Force x before computing the two replicated masks so different rows
can reuse the masks for a concrete residue and position. -/
def coreStep (m h t n x z : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) x (coreExpand m h t n 0 z)
    (fun k => coreExpand m h t n k.succ z)

def coreBlock7 (fixed : Bool) (m h t a b c d e f g : Nat) : Nat :=
  let z := Bool.casesOn (motive := fun _ => Nat) fixed (mask 128)
    (coreTests (Nat.mul 2 m) h 1 t)
  let z := coreStep m h t 1 a z
  let z := coreStep m h t 2 b z
  let z := coreStep m h t 4 c z
  let z := coreStep m h t 8 d z
  let z := coreStep m h t 16 e z
  let z := coreStep m h t 32 f z
  coreStep m h t 64 g z

def coreBlock8 (fixed : Bool) (m h t a b c d e f g u : Nat) : Nat :=
  coreStep m h t 128 u (coreBlock7 fixed m h t a b c d e f g)

def coreBlock9 (fixed : Bool) (m h t a b c d e f g u v : Nat) : Nat :=
  coreStep m h t 256 v (coreBlock8 fixed m h t a b c d e f g u)

def coreFilter (b : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ a => a)
    (fun _ go t a => Bool.casesOn (motive := fun _ => Nat) (Nat.beq a 0)
      (go (Nat.add t 256) (Nat.land a (zeros 129 n (b t)))) 0)

/-- Visit exactly the same sparse guard bits in the same order as fieldAll. -/
def coreFieldAll (fuel a : Nat) (check : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun z => Nat.beq z 0)
    (fun _ go z => Bool.casesOn (motive := fun _ => Bool) (Nat.beq z 0)
      (let i := pickField z
       check i && go (dropBit z (Nat.add (Nat.mul 129 i) 128))) true) fuel a

def coreChild (m : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | x::xs, i =>
    Bool.casesOn (motive := fun _ => Nat) (Nat.beq (Nat.land i 1) 0) (Nat.sub m x) x ::
      coreChild m xs (Nat.shiftRight i 1)

def coreAt (f : Nat → Bool) (i : Nat) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) i (f 0) (fun k => f k.succ)

def coreRun (fixed : Bool) (k m : Nat) (r : List Nat) (check : List Nat → Bool)
    (n : Nat) (build : Nat → Nat → Nat) : Bool :=
  let h := threshold k (Nat.mul 2 m)
  let t := Bool.casesOn (motive := fun _ => Nat) fixed 1 (Nat.lor h 1)
  let a := coreFilter (build h) n (Nat.div (Nat.sub (Nat.add m 256) t) 256) t (Packed.top 129 n)
  Nat.blt 0 h && Nat.ble (Nat.mul 2 h) (Nat.mul 2 m) &&
    Nat.ble (Nat.mul (numer k) (Nat.mul 2 m)) (Nat.mul h (denom k)) &&
    coreFieldAll n a (coreAt fun j => check (header fixed (coreChild m r j)))

/-- Match the shape once. Both field counts and replication strides then
remain literals even when every entry of the row came from a computation. -/
def coreScan (fixed : Bool) (k m : Nat) (r : List Nat) (check : List Nat → Bool) : Bool :=
  let run := coreRun fixed k m r check
  let fallback := scan fixed k m r check
  List.casesOn (motive := fun _ => Bool) r fallback fun a ra =>
  List.casesOn (motive := fun _ => Bool) ra fallback fun b rb =>
  List.casesOn (motive := fun _ => Bool) rb fallback fun c rc =>
  List.casesOn (motive := fun _ => Bool) rc fallback fun d rd =>
  List.casesOn (motive := fun _ => Bool) rd fallback fun e re =>
  List.casesOn (motive := fun _ => Bool) re fallback fun f rf =>
  List.casesOn (motive := fun _ => Bool) rf fallback fun g rg =>
  List.casesOn (motive := fun _ => Bool) rg
    (run 128 (fun h t => coreBlock7 fixed m h t a b c d e f g)) fun u ru =>
  List.casesOn (motive := fun _ => Bool) ru
    (run 256 (fun h t => coreBlock8 fixed m h t a b c d e f g u)) fun v rv =>
  List.casesOn (motive := fun _ => Bool) rv
    (run 512 (fun h t => coreBlock9 fixed m h t a b c d e f g u v)) (fun _ _ => fallback)

end Nine.Search
