import Nine.Search.Prime
import Nine.Proof.Exhaustion

namespace Nine.Search

/-- The numerator 1 works as soon as each nonzero residue is far enough.
This branch includes composite moduli. -/
theorem small_modulus {k p : ℕ} (hp : 1 < p) (hsize : numer k * p ≤ denom k) :
    Exhausted k p := by
  intro x _ hx _
  refine ⟨p, dvd_mul_right p _, by omega, Or.inl ⟨1,hp,?_⟩⟩
  intro i
  have hne : x i % p ≠ 0 := fun he => hx i (Nat.dvd_of_mod_eq_zero he)
  have hmod := Nat.mod_lt (x i) (show 0 < p by omega)
  have hone : 1 ≤ foldedRow x p 1 i := by
    rw [foldedRow, mul_one, folded]
    omega
  exact hsize.trans (Nat.le_mul_of_pos_left _ hone)

theorem job_sound {k p : ℕ} (h : job k p = true) : Exhausted k p := by
  rw [job,Bool.and_eq_true,Nat.blt_eq,Bool.or_eq_true,Nat.ble_eq] at h
  rcases h with ⟨hp,hs|ht⟩
  · exact small_modulus hp hs
  · exact primeCheck_sound (by omega) ht

theorem batch_sound {k : ℕ} {ps : List ℕ} (h : batch k ps = true) :
    ∀ p ∈ ps, Exhausted k p :=
  fun p hp => job_sound (List.all_eq_true.mp h p hp)

/-- A closed Boolean for the original list of 206 jobs. -/
def original : Bool := (List.range 7).all fun i => batch (i+3) (moduli (i+3))

theorem original_sound (h : original = true) : Target := by
  apply target_of_sieve
  intro k h₁ h₂
  have hb := List.all_eq_true.mp h (k-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h₁] at hb
  exact batch_sound hb

end Nine.Search
