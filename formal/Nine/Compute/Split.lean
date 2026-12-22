import Nine.Compute.Pieces

/-!
Split a proof by separating the cases of a finite list. All the numerical
data passed between pieces are indices of propositions. In particular the
names and the number of leaves need not be trusted.
-/

namespace Nine.Search

structure TaskData where
  w : Nat
  passTable : Nat
  adjTable : Nat
  finish : List Nat → Bool

namespace TaskData

def g (c : TaskData) := slot c.w c.passTable
def adj (c : TaskData) := slot c.w c.adjTable
def search (c : TaskData) := fastCover c.g c.adj c.w c.finish

def step (c : TaskData) (n t : Nat) (s : List Nat) (i a : Nat) :=
  c.search n (Nat.land t (c.g i)) (Nat.land a (c.adj i)) (i::s)

end TaskData

structure Done (c : TaskData) (n t a : Nat) (s : List Nat) : Prop where
  ok : c.search n t a s = true

structure Pool (c : TaskData) (n t a : Nat) (s : List Nat) (f u : Nat) : Prop where
  ok : branchAt (c.step n t s) f a u = true

theorem Pool.expand (c : TaskData) (n t a : Nat) (s : List Nat) (f u : Nat)
    (h : Done c n (Nat.land t (c.g (pick u))) (Nat.land a (c.adj (pick u))) (pick u :: s))
    (hs : Pool c n t (dropBit a (pick u)) s f (dropBit u (pick u))) :
    Pool c n t a s (f+1) u := by
  constructor
  change Bool.casesOn (motive := fun _ => Bool) (Nat.beq u 0)
    (c.step n t s (pick u) a &&
      branchAt (c.step n t s) f (dropBit a (pick u)) (dropBit u (pick u))) true = true
  have hh : c.step n t s (pick u) a = true := h.ok
  rw [hh,hs.ok]
  cases Nat.beq u 0 <;> rfl

theorem Done.expand (c : TaskData) (n t a : Nat) (s : List Nat)
    (h : Pool c (n+1) t a s c.w (opts c.g t a)) : Done c (n+2) t a s := by
  constructor
  rw [TaskData.search,fastCover,Bool.or_eq_true]
  exact Or.inr h.ok

def task (k p b gridData adjData : Nat) : TaskData :=
  ⟨width p,gridData,adjData,finishRow k p b⟩

theorem PairOK.fromData (k p b gridData adjData : Nat)
    (hg : gridData = pack (width p) (pass (numer k * p) (denom k) p) (width p))
    (ha : adjData = pack (width p) (compatible p b) (width p))
    (h : Done (task k p b gridData adjData) (k-2)
      (Nat.land (slot (width p) gridData b) (slot (width p) gridData 1))
      (start p b (slot (width p) adjData)) [b,1]) : PairOK k p b := by
  constructor
  subst gridData adjData
  rw [fastPair]
  split
  · exact h.ok
  · rfl

end Nine.Search
