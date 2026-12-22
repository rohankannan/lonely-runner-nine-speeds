import Nine.Compute.CoreScan
import Nine.Search.Screen

/-! The optimized scan agrees with the existing one on every input. -/

namespace Nine.Search
open Nine.Packed
variable {k p m n t h fuel a : Nat} {r : List Nat} {fixed : Bool}

private theorem casesIf {α : Type} (b : Bool) (f t : α) :
    Bool.casesOn (motive := fun _ => α) b f t = if b then t else f := by
  cases b <;> rfl

theorem coreGather_eq (u : Nat) : coreGather u = gather u := by
  simp only [coreGather, casesIf, Nat.beq_eq, gather]
  rfl

theorem coreTests_eq (q h x t : Nat) : coreTests q h x t = Packed.tests q h x t := by
  simp only [coreTests, casesIf, Bool.and_eq_true, Nat.blt_eq, and_assoc, coreGather_eq,
    Packed.tests]
  rfl

private theorem coreExpand_eq (m h t n x z : Nat) :
    coreExpand m h t n x z = duplicate 129 n
      (tmask (Nat.mul 2 m) h t x) (tmask (Nat.mul 2 m) h t (Nat.sub m x)) z := by
  simp only [coreExpand, coreTests_eq, tmask_eq, duplicate, broadcast, and_mask_eq_mod]
  have bound (a : Nat) : tests (Nat.mul 2 m) h a t < 2 ^ 129 :=
    Nat.lt_trans (tests_lt _ _ _ _) (by decide)
  rw [Nat.mod_eq_of_lt (bound x), Nat.mod_eq_of_lt (bound (Nat.sub m x))]
  rfl

theorem coreStep_eq (m h t n x z : Nat) :
    coreStep m h t n x z = duplicate 129 n
      (tmask (Nat.mul 2 m) h t x) (tmask (Nat.mul 2 m) h t (Nat.sub m x)) z := by
  cases x <;> apply coreExpand_eq

theorem coreBlock7_eq (fixed : Bool) (m h t a b c d e f g : Nat) :
    coreBlock7 fixed m h t a b c d e f g = block fixed m h t [a,b,c,d,e,f,g] := by
  simp only [coreBlock7, coreStep_eq, casesIf, coreTests_eq, block, lines, tmask_eq]

theorem coreBlock8_eq (fixed : Bool) (m h t a b c d e f g u : Nat) :
    coreBlock8 fixed m h t a b c d e f g u = block fixed m h t [a,b,c,d,e,f,g,u] := by
  simp only [coreBlock8, coreBlock7_eq, coreStep_eq, block, lines]

theorem coreBlock9_eq (fixed : Bool) (m h t a b c d e f g u v : Nat) :
    coreBlock9 fixed m h t a b c d e f g u v = block fixed m h t [a,b,c,d,e,f,g,u,v] := by
  simp only [coreBlock9, coreBlock8_eq, coreStep_eq, block, lines]

theorem coreFilter_eq {build : Nat → Nat} (hb : ∀ t, build t = block fixed m h t r)
    (n fuel t a : Nat) :
    coreFilter build n fuel t a = filtered fixed m h n r fuel t a := by
  induction fuel generalizing a t with
  | zero => rfl
  | succ fuel ih =>
    change Bool.casesOn (motive := fun _ => Nat) (Nat.beq a 0)
      (coreFilter build n fuel (Nat.add t 256) (Nat.land a (zeros 129 n (build t)))) 0 = _
    rw [casesIf, ih, hb, filtered]
    simp only [Nat.beq_eq, beq_iff_eq]

theorem coreFieldAll_zero (a : Nat) (check : Nat → Bool) :
    coreFieldAll 0 a check = (a == 0) := by
  change Nat.beq a 0 = (a == 0)
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq, beq_iff_eq]

theorem coreFieldAll_succ (fuel a : Nat) (check : Nat → Bool) :
    coreFieldAll (fuel+1) a check =
      if a = 0 then true else
        check (pickField a) &&
          coreFieldAll fuel (dropBit a (129 * pickField a + 128)) check := by
  change Bool.casesOn (motive := fun _ => Bool) (Nat.beq a 0)
    (check (pickField a) &&
      coreFieldAll fuel (dropBit a (129 * pickField a + 128)) check) true = _
  rw [casesIf]
  simp only [Nat.beq_eq]

theorem coreFieldAll_eq (fuel a : Nat) (check : Nat → Bool) :
    coreFieldAll fuel a check = fieldAll fuel a check := by
  induction fuel generalizing a with
  | zero => rw [coreFieldAll_zero, fieldAll]
  | succ fuel ih =>
    rw [coreFieldAll_succ, ih, fieldAll]
    simp only [beq_iff_eq]
    rfl

theorem coreChild_eq (m : Nat) (r : List Nat) (i : Nat) :
    coreChild m r i = child m r i := by
  induction r generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [coreChild, child, casesIf, ih]
    change ((if Nat.beq (i &&& 1) 0 then x else m - x) :: child m xs (i >>> 1)) = _
    simp only [Nat.beq_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem coreAt_eq (f : Nat → Bool) (i : Nat) : coreAt f i = f i := by
  cases i <;> rfl


/-- A separate proof of each predicate can be used to discharge their
conjunction over the same live children. -/
theorem coreFieldAll_and (fuel a : Nat) (left right : Nat → Bool) :
    coreFieldAll fuel a (fun i => left i && right i) =
      (coreFieldAll fuel a left && coreFieldAll fuel a right) := by
  induction fuel generalizing a with
  | zero => simp only [coreFieldAll_zero, Bool.and_self]
  | succ fuel ih =>
    rw [coreFieldAll_succ, coreFieldAll_succ, coreFieldAll_succ]
    split
    · rfl
    rw [ih]
    ac_rfl

theorem coreRun_eq {check : List Nat → Bool} {build : Nat → Nat → Nat}
    (hn : n = 2^r.length) (hb : ∀ h t, build h t = block fixed m h t r) :
    coreRun fixed k m r check n build = scan fixed k m r check := by
  have hc : coreAt (fun j => check (header fixed (coreChild m r j))) =
      fun j => check (header fixed (child m r j)) := by
    funext j
    rw [coreAt_eq, coreChild_eq]
  rw [coreRun, hc, hn]
  simp only [casesIf, coreFieldAll_eq, coreFilter_eq (hb _), scan]
  rfl

theorem coreScan_eq_scan (fixed : Bool) (k m : Nat) (r : List Nat)
    (check : List Nat → Bool) : coreScan fixed k m r check = scan fixed k m r check := by
  rcases r with _ | ⟨a,r⟩
  · rfl
  rcases r with _ | ⟨b,r⟩
  · rfl
  rcases r with _ | ⟨c,r⟩
  · rfl
  rcases r with _ | ⟨d,r⟩
  · rfl
  rcases r with _ | ⟨e,r⟩
  · rfl
  rcases r with _ | ⟨f,r⟩
  · rfl
  rcases r with _ | ⟨g,r⟩
  · rfl
  rcases r with _ | ⟨u,r⟩
  · exact coreRun_eq (fixed := fixed) (k := k) (m := m) (r := [a,b,c,d,e,f,g])
      (check := check) (n := 128) (build := fun h t => coreBlock7 fixed m h t a b c d e f g)
      (by simp) (fun h t => coreBlock7_eq fixed m h t a b c d e f g)
  rcases r with _ | ⟨v,r⟩
  · exact coreRun_eq (fixed := fixed) (k := k) (m := m) (r := [a,b,c,d,e,f,g,u])
      (check := check) (n := 256) (build := fun h t => coreBlock8 fixed m h t a b c d e f g u)
      (by simp) (fun h t => coreBlock8_eq fixed m h t a b c d e f g u)
  rcases r with _ | ⟨_,_⟩
  · exact coreRun_eq (fixed := fixed) (k := k) (m := m) (r := [a,b,c,d,e,f,g,u,v])
      (check := check) (n := 512) (build := fun h t => coreBlock9 fixed m h t a b c d e f g u v)
      (by simp) (fun h t => coreBlock9_eq fixed m h t a b c d e f g u v)
  · rfl

theorem coreScan_sound {check : List Nat → Bool}
    (hm : 0 < m) (hd : 2*m ∣ Nine.top p) (he : fixed = true → 2 ∣ m)
    (hc : ∀ row, check row = true → Safe k p (2*m) row)
    (hscan : coreScan fixed k m r check = true) : Safe k p m (header fixed r) := by
  rw [coreScan_eq_scan] at hscan
  exact scan_sound hm hd he hc hscan

end Nine.Search
