import Nine.Search.Mask
import Nine.Search.Costs
import Nine.Search.Short

/-!
A common checker for the first dyadic lift and the subsequent lifts.
All-success output is sound without trusting how the proposed multipliers,
screening times, or search order were chosen.
-/

namespace Nine.Search

variable {k p m s : ℕ} {r : List ℕ} {x : Fin k → ℕ}

theorem grid_reject (hm : 0 < m)
    (h : ∀ y ∈ r, numer k * m ≤ folded m (y*s) * denom k) : Rejects k m r := by
  rintro v ⟨u,hu,hp⟩
  refine ⟨m,dvd_refl _,hm,Or.inl ⟨(u*s)%m,Nat.mod_lt _ hm,?_⟩⟩
  intro i
  have hi := h _ (hp.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  rw [foldedRow, folded_mul _ _ _ hm, mul_assoc] at hi
  simpa only [foldedRow, folded, Nat.mul_mod_mod] using hi

theorem Represents.rescale (hm : 0 < m) (hs : Nat.Coprime s m)
    (h : Represents x m r) : Represents x m (rescale m s r) := by
  obtain ⟨u,hu,hp⟩ := h
  refine ⟨u*s,hu.mul_left hs,?_⟩
  have hh := hp.map fun a => folded m (a*s)
  rw [List.map_ofFn] at hh
  simp only [Function.comp_def, foldedRow, folded_mul _ _ _ hm, mul_assoc] at hh
  exact hh

theorem withNormalized_sound {check : List ℕ → Bool} (hm : 0 < m)
    (hc : ∀ r, check r = true → Safe k p m r)
    (h : withNormalized m r check = true) : Safe k p m r := by
  simp only [withNormalized, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  intro v hi hr
  exact hc _ h.2 v hi ((hr.rescale hm h.1.1).perm (List.perm_cons_erase h.1.2))

theorem smallCheck_sound (hm : 0 < m) (h : smallCheck k m r = true) :
    Rejects k m r := by
  obtain ⟨_,_,hs⟩ := List.any_eq_true.mp h
  exact shortAt_sound hm hs

theorem branch_sound {fixed : Bool} {check : List ℕ → Bool}
    (hm : 0 < m) (hd : 2*m ∣ top p) (he : fixed = true → 2 ∣ m)
    (hc : ∀ row, check row = true → Safe k p (2*m) row)
    (h : branch fixed k m r check = true) : Safe k p m (header fixed r) := by
  intro v hi hr
  have hl : ∃ j < 2^r.length, Represents v (2*m) (header fixed (child m r j)) := by
    cases fixed
    · exact Represents.lift hm hr
    · exact Represents.lift_one hm (he rfl) hr
  obtain ⟨j,hj,hrep⟩ := hl
  let mask := screen fixed (numer k * (2*m)) (denom k) m r ((m+1)/2) 1 (full (2^r.length))
  by_cases hbit : mask.testBit j = true
  · have hcheck := bitAll_sound h j hbit
    exact hc _ hcheck _ hi hrep
  obtain ⟨t,ht⟩ := screen_sound (full_has hj) hbit
  exact (grid_reject (by omega : 0 < 2*m) ht _ hrep).mono hd

theorem descend_sound {d fuel : ℕ} (hm : 0 < m) (he : 2 ∣ m) (hd : 1 < d)
    (hdiv : d ∣ m) (hbound : 2^fuel*m ∣ top p) (h : descend k fuel m d r = true) :
    Safe k p m r := by
  induction fuel generalizing m d r with
  | zero =>
    simp only [pow_zero,one_mul] at hbound
    rw [descend, Bool.or_eq_true] at h
    rcases h with hs|hs
    · exact (shiftCheck_sound hm hd hdiv hs).safe hbound
    exact (smallCheck_sound hm hs).safe hbound
  | succ fuel ih =>
    have hd' : m ∣ top p := (dvd_mul_left _ _).trans hbound
    rw [pow_succ,mul_assoc] at hbound
    rw [descend, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (hs|hs)|hs
    · exact (shiftCheck_sound hm hd hdiv hs).safe hd'
    · exact (smallCheck_sound hm hs).safe hd'
    rw [Bool.and_eq_true, beq_iff_eq] at hs
    rw [hs.1]
    apply branch_sound (fixed:=true) hm ((dvd_mul_left _ _).trans hbound) (fun _ => he) _ hs.2
    intro row hrow
    exact ih (by omega) (dvd_mul_right _ _) (by omega)
      (Nat.mul_dvd_mul_left 2 hdiv) hbound hrow

theorem liftCheck_sound (hp : 0 < p) (h : liftCheck k p r = true) : Safe k p p r := by
  have htop : 2^15 * (2*p) = top p := by unfold top; ring
  have hd : 2*p ∣ top p := htop ▸ dvd_mul_left _ _
  rw [liftCheck, Bool.or_eq_true] at h
  rcases h with hs|hb
  · obtain ⟨_,_,ht⟩ := List.any_eq_true.mp hs
    exact (shortAt_sound hp ht).safe (dvd_mul_right p _)
  apply branch_sound (fixed:=false) hp hd (by simp) _ hb
  intro row hrow
  rw [Bool.or_eq_true] at hrow
  rcases hrow with hs|hn
  · exact (shiftCheck_sound (by omega) (by decide : 1 < 2) (dvd_mul_right _ _) hs).safe hd
  apply withNormalized_sound (by omega) _ hn
  intro w hw
  exact descend_sound (by omega) (dvd_mul_right _ _) (by decide : 1 < 2)
    (dvd_mul_right _ _) (dvd_of_eq htop) hw

end Nine.Search
