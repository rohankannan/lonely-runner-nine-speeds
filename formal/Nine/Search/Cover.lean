import Nine.Search.Table

/-!
A verified hitting-set search for multisets. The invariant says that every
as-yet-untested numerator has at least one obstruction among the remaining
entries. Once no numerators remain we still enumerate all completions.
-/

namespace Nine.Search

def Symmetric (g : Matrix) : Prop := ∀ i j, (g i).testBit j = (g j).testBit i

def MustHit (g : Matrix) (r : List ℕ) (times : ℕ) : Prop :=
  ∀ t, times.testBit t = true → ∃ y ∈ r, (g t).testBit y = false

def Clique (adj : Matrix) (r : List ℕ) : Prop :=
  ∀ y ∈ r, InMask r (adj y)

variable {g adj : Matrix} {r s : List ℕ} {times allowed i fuel : ℕ}

theorem MustHit.erase (h : MustHit g r times) (hsym : Symmetric g) (i : ℕ) :
    MustHit g (r.erase i) (Nat.land times (g i)) := by
  intro t ht
  change (times &&& g i).testBit t = true at ht
  rw [Nat.testBit_and, Bool.and_eq_true] at ht
  obtain ⟨a,ha,hb⟩ := h t ht.1
  have hne : a ≠ i := by
    rintro rfl
    rw [hsym, ht.2] at hb
    contradiction
  exact ⟨a,(List.mem_erase_of_ne hne).mpr ha,hb⟩

theorem Clique.erase (h : Clique adj r) (i : ℕ) : Clique adj (r.erase i) :=
  fun _ ha _ hb => h _ (List.mem_of_mem_erase ha) _ (List.mem_of_mem_erase hb)

theorem InMask.restrict (ha : InMask r allowed) (hc : Clique adj r) (hi : i ∈ r) :
    InMask (r.erase i) (Nat.land allowed (adj i)) := by
  intro a h
  have h' := List.mem_of_mem_erase h
  change (allowed &&& adj i).testBit a = true
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨ha a h',hc i hi a h'⟩

theorem lastSlot_keeps (h : MustHit g [i] times) (ha : allowed.testBit i = true) :
    (lastSlot g fuel times allowed).testBit i = true := by
  induction fuel generalizing times allowed with
  | zero => exact ha
  | succ n ih =>
    rw [lastSlot]
    split
    · exact ha
    next hn =>
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
      obtain ⟨y,hy,hb⟩ := h _ (Nat.testBit_log2 hn.2)
      rw [List.mem_singleton.mp hy] at hb
      apply ih _ (eraseBits_keeps ha hb)
      intro t ht
      change (times ^^^ (times &&& (1 <<< times.log2))).testBit t = true at ht
      rw [Nat.testBit_xor,Nat.testBit_and] at ht
      apply h
      cases hh : times.testBit t
      · simp [hh] at ht
      · rfl

theorem options_meets (h : MustHit g r times) (ha : InMask r allowed) (hn : 0 < r.length) :
    ∃ j ∈ r, (options g times allowed).testBit j = true := by
  rw [options]
  split
  · cases r with
    | nil => simp at hn
    | cons a r => exact ⟨a,by simp,ha _ (by simp)⟩
  next ht =>
    simp only [beq_iff_eq] at ht
    obtain ⟨a,hm,hb⟩ := h _ (Nat.testBit_log2 ht)
    exact ⟨a,hm,eraseBits_keeps (ha a hm) hb⟩

theorem erase_perm (hi : i ∈ r) (s : List ℕ) :
    (r ++ s).Perm (r.erase i ++ i::s) := by
  apply ((List.perm_cons_erase hi).append_right s).trans
  exact List.perm_append_comm_assoc [i] _ _

theorem cover_sound {n : ℕ} {check : List ℕ → Bool}
    (hsym : Symmetric g) (hlen : r.length = n)
    (ht : MustHit g r times) (ha : InMask r allowed) (hadj : Clique adj r)
    (h : cover g adj fuel check n times allowed s = true) :
    ∃ l, (r ++ s).Perm l ∧ check l = true := by
  induction n generalizing r times allowed s with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hlen,List.nil_append]
    exact ⟨s,List.Perm.refl _,h⟩
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hlen
      have hbit := lastSlot_keeps (fuel:=fuel) ht (ha _ (by simp))
      rw [cover] at h
      exact ⟨i::s,List.Perm.refl _,bitAll_sound h i hbit⟩
    | succ n =>
      rw [cover] at h
      obtain ⟨i,hi,a,hm,hc⟩ := choices_sound h ha (options_meets ht ha (by omega))
      have hl : (r.erase i).length = n+1 := by rw [List.length_erase_of_mem hi, hlen]; omega
      obtain ⟨l,perm,hcheck⟩ := ih hl (ht.erase hsym i) (hm.restrict hadj hi) (hadj.erase i) hc
      exact ⟨l,(erase_perm hi s).trans perm,hcheck⟩

end Nine.Search
