import Nine.Search.Screen

namespace Nine.Search

variable {k p m : ℕ} {r : List ℕ}

theorem fastDescend_sound {d fuel : ℕ} (hm : 0 < m) (he : 2 ∣ m) (hd : 1 < d)
    (hdiv : d ∣ m) (hbound : 2^fuel*m ∣ top p) (h : fastDescend k fuel m d r = true) :
    Safe k p m r := by
  induction fuel generalizing m d r with
  | zero =>
    simp only [pow_zero,one_mul] at hbound
    rw [fastDescend, Bool.or_eq_true] at h
    rcases h with hs|hs
    · exact (shiftCheck_sound hm hd hdiv hs).safe hbound
    exact (smallCheck_sound hm hs).safe hbound
  | succ fuel ih =>
    have hd' : m ∣ top p := (dvd_mul_left _ _).trans hbound
    rw [pow_succ,mul_assoc] at hbound
    rw [fastDescend, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (hs|hs)|hs
    · exact (shiftCheck_sound hm hd hdiv hs).safe hd'
    · exact (smallCheck_sound hm hs).safe hd'
    rw [Bool.and_eq_true, beq_iff_eq] at hs
    rw [hs.1]
    apply scan_sound (fixed:=true) hm ((dvd_mul_left _ _).trans hbound) (fun _ => he) _ hs.2
    intro row hrow
    exact ih (by omega) (dvd_mul_right _ _) (by omega)
      (Nat.mul_dvd_mul_left 2 hdiv) hbound hrow

theorem fastLift_sound (hp : 0 < p) (h : fastLift k p r = true) : Safe k p p r := by
  have htop : 2^15 * (2*p) = top p := by unfold top; ring
  have hd : 2*p ∣ top p := htop ▸ dvd_mul_left _ _
  rw [fastLift, Bool.or_eq_true] at h
  rcases h with hs|hb
  · obtain ⟨_,_,ht⟩ := List.any_eq_true.mp hs
    exact (shortAt_sound hp ht).safe (dvd_mul_right p _)
  apply scan_sound (fixed:=false) hp hd (by simp) _ hb
  intro row hrow
  rw [Bool.or_eq_true] at hrow
  rcases hrow with hs|hn
  · exact (shiftCheck_sound (by omega) (by decide : 1 < 2) (dvd_mul_right _ _) hs).safe hd
  apply withNormalized_sound (by omega) _ hn
  intro w hw
  exact fastDescend_sound (by omega) (dvd_mul_right _ _) (by decide : 1 < 2)
    (dvd_mul_right _ _) (dvd_of_eq htop) hw

end Nine.Search
