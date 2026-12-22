import Nine.Compute.NineStep
import Nine.Search.Protect
import Nine.Search.CoreScan

namespace Nine.Search
variable {p m d fuel s : ℕ} {r : List ℕ}

theorem trySmall_sound (hm : 0 < m) (h : trySmall m s r = true) : Rejects 9 m r := by
  rw [trySmall,Bool.and_eq_true] at h
  exact shortAt_sound hm h.2

theorem nineStop_sound (hm : 0 < m) (hd : d ∣ m)
    (h : nineStop m d r = true) : Rejects 9 m r := by
  simp only [nineStop, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨h₁,h₂⟩ | ⟨_,(h₁|h₁)|h₁⟩
  · exact shiftCheck_sound hm (by omega) hd h₂
  · exact trySmall_sound hm h₁
  · exact protect_sound hm h₁
  · obtain ⟨_,_,ht⟩ := List.any_eq_true.mp h₁
    exact trySmall_sound hm ht

theorem fixOne_sound {check : List ℕ → Bool} (h : fixOne r check = true) :
    ∃ t, r = 1 :: t ∧ check t = true := by
  cases r with
  | nil => contradiction
  | cons x r =>
    change (Nat.beq x 1 && check r) = true at h
    rw [Bool.and_eq_true,Nat.beq_eq] at h
    exact ⟨r, by rw [h.1], h.2⟩

theorem nineStep_sound (hm : 0 < m) (he : 2 ∣ m) (hd : d ∣ m)
    (hbound : 2^fuel*m ∣ top p) (h : nineStep fuel m d r = true) :
    Safe 9 p m r := by
  induction fuel generalizing m d r with
  | zero =>
    simp only [pow_zero,one_mul] at hbound
    exact (nineStop_sound hm hd h).safe hbound
  | succ fuel ih =>
    have hd' : m ∣ top p := (dvd_mul_left _ _).trans hbound
    rw [pow_succ,mul_assoc] at hbound
    rw [nineStep,Bool.or_eq_true] at h
    rcases h with hs|hs
    · exact (nineStop_sound hm hd hs).safe hd'
    obtain ⟨t,rfl,hcheck⟩ := fixOne_sound hs
    apply coreScan_sound (fixed:=true) hm ((dvd_mul_left _ _).trans hbound) (fun _ => he) _ hcheck
    intro row hrow
    exact ih (by omega) (dvd_mul_right _ _) (Nat.mul_dvd_mul_left 2 hd) hbound hrow

end Nine.Search
