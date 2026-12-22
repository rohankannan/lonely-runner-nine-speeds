import Nine.Compute.Fast
import Nine.Search.FastLift
import Nine.Search.Pairs
import Nine.Search.PositionBest
import Nine.Search.Sound

/-! Soundness of the search with checked bit indices and a packed final pair. -/
namespace Nine.Search

variable {g adj : Matrix} {r s : List ℕ} {times allowed viable w n i fuel k p : ℕ}

theorem chooseBit_eq (t : ℕ) : chooseBit t = t.testBit (pick t) := by
  have hh (x : ℕ) : x &&& 1 = (x.testBit 0).toNat := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  change Nat.blt 0 ((t >>> pick t) &&& 1) = _
  rw [hh,Nat.testBit_shiftRight,Nat.add_zero]
  cases t.testBit (pick t) <;> rfl

theorem visit_sound {check : ℕ → Bool} (h : visit check fuel allowed = true)
    (hi : allowed.testBit i = true) : check i = true := by
  induction fuel generalizing allowed with
  | zero => simp [Nat.beq_eq.mp h] at hi
  | succ f ih =>
    change Bool.casesOn (motive := fun _ => Bool) (Nat.beq allowed 0)
      (check (pick allowed) && visit check f (dropBit allowed (pick allowed))) true = true at h
    cases he : Nat.beq allowed 0
    · rw [he] at h
      have hc := Bool.and_eq_true _ _ |>.mp h
      by_cases heq : pick allowed = i
      · exact heq ▸ hc.1
      exact ih hc.2 (dropBit_keeps hi heq)
    · simp [Nat.beq_eq.mp he] at hi

theorem branchAt_sound {check : ℕ → ℕ → Bool}
    (h : branchAt check fuel allowed viable = true) (ha : InMask r allowed)
    (hv : ∃ j ∈ r, viable.testBit j = true) :
    ∃ i ∈ r, ∃ a, InMask r a ∧ check i a = true := by
  induction fuel generalizing allowed viable with
  | zero => simp [Nat.beq_eq.mp h] at hv
  | succ f ih =>
    let i := pick viable
    change Bool.casesOn (motive := fun _ => Bool) (Nat.beq viable 0)
        (check i allowed && branchAt check f (dropBit allowed i) (dropBit viable i)) true = true at h
    cases he : Nat.beq viable 0
    · rw [he] at h
      have hc := Bool.and_eq_true _ _ |>.mp h
      by_cases hi : i ∈ r
      · exact ⟨_,hi,allowed,ha,hc.1⟩
      apply ih hc.2
      · exact fun j hj => dropBit_keeps (ha j hj) (by rintro e; exact hi (e.symm ▸ hj))
      obtain ⟨j,hj,hbit⟩ := hv
      exact ⟨j,hj,dropBit_keeps hbit (by rintro e; exact hi (e.symm ▸ hj))⟩
    · simp [Nat.beq_eq.mp he] at hv

theorem last_keeps (h : MustHit g [i] times) (ha : allowed.testBit i = true) :
    (last g fuel times allowed).testBit i = true := by
  induction fuel generalizing times allowed with
  | zero => exact ha
  | succ f ih =>
    change (Bool.casesOn (motive := fun _ => ℕ) (Nat.beq allowed 0)
      (Bool.casesOn (motive := fun _ => ℕ) (chooseBit times) allowed
        (last g f (dropBit times (pick times)) (eraseBits allowed (g (pick times))))) 0).testBit i = true
    cases he : Nat.beq allowed 0
    · rw [chooseBit_eq]
      cases ht : times.testBit (pick times)
      · exact ha
      obtain ⟨y,hy,hb⟩ := h _ ht
      rw [List.mem_singleton.mp hy] at hb
      exact ih (h.dropBit _) (eraseBits_keeps ha hb)
    · simp [Nat.beq_eq.mp he] at ha

theorem opts_meets (h : MustHit g r times) (ha : InMask r allowed) (hn : 0 < r.length) :
    ∃ j ∈ r, (opts g times allowed).testBit j = true := by
  rw [opts,chooseBit_eq]
  cases ht : times.testBit (pick times)
  · cases r with
    | nil => simp at hn
    | cons a r => exact ⟨a,by simp,ha _ (by simp)⟩
  · obtain ⟨a,hm,hb⟩ := h _ ht
    exact ⟨a,hm,eraseBits_keeps (ha a hm) hb⟩

theorem fastCover_sound {check : List ℕ → Bool}
    (hsym : Symmetric g) (hlen : r.length = n) (hw : ∀ i ∈ r, i < w)
    (ht : MustHit g r times) (ha : InMask r allowed) (hadj : Clique adj r)
    (h : fastCover g adj w check n times allowed s = true) :
    ∃ l, (r ++ s).Perm l ∧ check l = true := by
  induction n generalizing r times allowed s with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hlen,List.nil_append]
    exact ⟨s,List.Perm.refl _,h⟩
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hlen
      have hbit := last_keeps (fuel:=w) ht (ha _ (by simp))
      rw [fastCover] at h
      exact ⟨i::s,List.Perm.refl _,visit_sound h hbit⟩
    | succ n =>
      rw [fastCover,Bool.or_eq_true] at h
      rcases h with he|h
      · rw [Bool.and_eq_true,Nat.beq_eq,prunePair,Nat.beq_eq] at he
        rw [he.1] at hlen
        obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hlen
        exact (finalPairsAllowed_ne_zero (hw i (by simp)) (hw j (by simp)) ht ha he.2).elim
      obtain ⟨i,hi,a,hm,hc⟩ := branchAt_sound h ha (opts_meets ht ha (by omega))
      have hl : (r.erase i).length = n+1 := by rw [List.length_erase_of_mem hi, hlen]; omega
      obtain ⟨l,perm,hcheck⟩ :=
        ih hl (fun _ h => hw _ (List.mem_of_mem_erase h)) (ht.erase hsym i)
          (hm.restrict hadj hi) (hadj.erase i) hc
      exact ⟨l,(erase_perm hi s).trans perm,hcheck⟩

theorem fastPrime_sound (h : fastPrime k p = true) : Exhausted k p := by
  simp only [fastPrime, fastInitial, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hk,hp⟩,hu⟩,hg⟩,hc⟩ := h
  intro v hb hn ho
  have hi : Input p v := ⟨hb,hn,ho⟩
  by_contra hf
  obtain ⟨b,r,hb₁,hb₂,hr,hcomp,hmin⟩ := position_best hp hk hu hg hi hf
  unfold width at hb₂
  have ht := hc (b-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 2 ≤ b), fastPair,
    ite_eq_left (hcomp b (by simp) 1 (by simp))] at ht
  obtain ⟨ha,hadj⟩ := start_spec hp hi hr (clique_of_compatible hp hi hr hcomp)
  have hlen : r.length = k-2 := by
    have hl := hr.length
    simp only [List.length_cons] at hl
    omega
  have hw : ∀ i ∈ r, i < width p := fun i h => (hr.range hp hi i (by simp [h])).2
  obtain ⟨l,hl,hcheck⟩ :=
    fastCover_sound (grid_symmetric k p) hlen hw (grid_hits hp hf hr) ha hadj ht
  have hperm : (b::1::r).Perm l := List.perm_append_comm.trans hl
  rw [finishRow, hmin l hperm, Bool.false_or] at hcheck
  exact hf (fastLift_sound hp hcheck v hi (hr.perm hperm))

theorem fastJob_sound (h : fastJob k p = true) : Exhausted k p := by
  rw [fastJob,Bool.and_eq_true,Nat.blt_eq,Bool.or_eq_true,Nat.ble_eq] at h
  rcases h with ⟨hp,hs|ht⟩
  · exact small_modulus hp hs
  · exact fastPrime_sound ht

end Nine.Search
