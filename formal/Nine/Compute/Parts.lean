import Nine.Compute.Tables
import Nine.Compute.Split

/-! A proof for a complete job, with the leaf checker left as a parameter.
The table specifications and the search invariant are proved independently. -/
namespace Nine.Search

abbrev Leaf := List Nat → Bool

def work (p b g a : Nat) (leaf : Leaf) : TaskData :=
  ⟨width p,g,a,fun s => skip p b s || leaf s⟩

def ratio (k p b : Nat) (leaf : Leaf) : Bool :=
  if compatible p b b 1 then
    let c := work p b (gridData k p) (neighborData p b) leaf
    c.search (k-2) (Nat.land (c.g b) (c.g 1)) (start p b c.adj) [b,1]
  else true

structure RowChecked (c : TaskData) (s : List Nat) : Prop where
  ok : c.finish s = true

structure LastPool (c : TaskData) (s : List Nat) (fuel bits : Nat) : Prop where
  ok : visit (fun i => c.finish (i::s)) fuel bits = true

theorem LastPool.expand (c : TaskData) (s : List Nat) (f u : Nat)
    (h : RowChecked c (pick u :: s)) (hs : LastPool c s f (dropBit u (pick u))) :
    LastPool c s (f+1) u := by
  constructor
  change Bool.casesOn (motive := fun _ => Bool) (Nat.beq u 0)
    (c.finish (pick u :: s) &&
      visit (fun i => c.finish (i::s)) f (dropBit u (pick u))) true = true
  rw [h.ok,hs.ok]
  cases Nat.beq u 0 <;> rfl

theorem Done.last (c : TaskData) (t a : Nat) (s : List Nat)
    (h : LastPool c s c.w (last c.g c.w t a)) : Done c 1 t a s :=
  ⟨h.ok⟩

structure Ratio (k p b : Nat) (leaf : Leaf) : Prop where
  ok : ratio k p b leaf = true

theorem Ratio.ofData (k p b g a : Nat) (leaf : Leaf)
    (hg : gridData k p = g) (ha : neighborData p b = a)
    (h : Done (work p b g a leaf) (k-2)
      (Nat.land (slot (width p) g b) (slot (width p) g 1))
      (start p b (slot (width p) a)) [b,1]) : Ratio k p b leaf := by
  constructor
  rw [ratio,hg,ha]
  split
  · exact h.ok
  · rfl

structure Ratios (k p n : Nat) (leaf : Leaf) : Prop where
  ok : ((List.range n).all fun i => ratio k p (i+2) leaf) = true

theorem Ratios.zero (k p) (leaf) : Ratios k p 0 leaf := ⟨rfl⟩

theorem Ratios.add {k p n leaf} (a : Ratios k p n leaf) (b : Ratio k p (n+2) leaf) :
    Ratios k p (n+1) leaf := by
  constructor
  rw [List.range_succ,List.all_append,a.ok, List.all_cons,b.ok,List.all_nil]
  rfl

structure Checked (k p : Nat) (leaf : Leaf) : Prop where
  initial : fastInitial k p = true
  all : Ratios k p (p/2-1) leaf

end Nine.Search
