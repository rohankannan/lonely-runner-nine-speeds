import Nine.Compute.Fast

/-! Bounded proof pieces. The individual kernel reductions need not share
a cache. Each junction requires all the indicated child proofs. -/
namespace Nine.Search

/-- Pairs b=2,…,n+1. -/
structure Batch (k p n : Nat) : Prop where
  ok : ((List.range n).all fun i => fastPair k p (i+2) (grid k p)) = true

structure PairOK (k p b : Nat) : Prop where
  ok : fastPair k p b (grid k p) = true

theorem Batch.zero (k p) : Batch k p 0 := ⟨rfl⟩

theorem Batch.add {k p n} (a : Batch k p n) (b : PairOK k p (n+2)) : Batch k p (n+1) := by
  constructor
  rw [List.range_succ,List.all_append,a.ok, List.all_cons,b.ok,List.all_nil]
  rfl

structure JobOK (k p : Nat) : Prop where
  ok : fastJob k p = true

theorem Batch.done {k p} (h : Batch k p (p/2-1)) (hp : Nat.blt 1 p = true)
    (hi : fastInitial k p = true) : JobOK k p := by
  constructor
  rw [fastJob,hp,fastPrime,hi,h.ok]
  simp

end Nine.Search
