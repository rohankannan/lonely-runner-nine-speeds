import Nine.Helpers.GapShift
import Nine.Proof.Base
import Nine.Proof.Plane
import Nine.Helpers.Parallel

/-! Derive the original target from the explicit, bounded sieve. -/

namespace Nine

variable {k : ℕ} {x : Fin k → ℕ} {v : Fin k → ℤ} {m : ℕ}

theorem closed_forces_win (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hv : Eligible v) (hg : Primitive v) (hm : 0 < m)
    (hr : ∀ i, x i ≡ (v i).toNat [MOD m])
    (h : ClosedBranch x m) : Wins v (goal k) := by
  rcases h with ⟨s,_,hc⟩ | ⟨hd,hc⟩ | ⟨s,_,hn,hs,hc⟩ | ⟨rfl,hgap⟩
  · have hx : Clears (fun i => (v i).toNat) m s := by
      intro i
      have hmod : x i * s % m = (v i).toNat * s % m := (hr i).mul_right s
      simpa only [foldedRow, folded, hmod] using hc i
    have hwin := hx.wins hm
    rwa [abs_toNat hv.pos] at hwin
  · apply solve_shift (by omega) h₂ he hv hg hd
    have hs (i : Fin k) : shiftCost (numer k) (denom k) m (x i) =
        shiftCost (numer k) (denom k) m (v i) := by
      rw [shiftCost_congr (hr i), Int.toNat_of_nonneg (hv.pos i).le]
    simpa only [hs] using hc
  · let w (i) := center m (x i * s)
    have hw (i) : |w i| = (foldedRow x m s i : ℤ) := center_abs m _ hm
    have hnon : ∃ i, w i ≠ 0 := by
      obtain ⟨i,hi⟩ := hn
      exact ⟨i,fun h => hi (by have := hw i; rw [h,abs_zero] at this; omega)⟩
    have hsmall (i) : |w i| * scale k ≤ (m : ℤ) := by
      rw [hw]
      exact_mod_cast hs i
    have hcong (i) : w i ≡ (s : ℤ) * v i [ZMOD (m : ℤ)] := by
      apply (center_mod m _).trans
      have hmul := Int.natCast_modEq_iff.mpr ((hr i).mul_right s)
      rw [Nat.cast_mul (v i).toNat, Int.toNat_of_nonneg (hv.pos i).le, mul_comm (v i)] at hmul
      exact hmul
    by_contra hf
    have hp := short_parallel (valid_moduli h₁ h₂).1 hm (plane_bound h₁ h₂ he hv)
      hf hsmall ⟨s,hcong⟩
    have ht := parallel_transfer hv hg hnon hp
    simp only [hw] at ht
    exact hf (ht.2 (hc.wins ht.1))
  · exact gapShift_forces_win he hv hr hgap

theorem exhaustion_impossible {p : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hv : Eligible v) (hg : Primitive v) (hf : ¬ Wins v (goal k))
    (hp' : 1 < p) (havoid : ∀ i, ¬ (p : ℤ) ∣ v i) (hex : Exhausted k p) : False := by
  have htop : 0 < top p := by unfold top; positivity
  let x (i) := (v i).toNat % top p
  have hres {m : ℕ} (hd : m ∣ top p) (i) : x i ≡ (v i).toNat [MOD m] :=
    Nat.mod_mod_of_dvd _ hd
  have notdvd {m : ℕ} (hd : m ∣ top p) (i) (h : ¬ (m : ℤ) ∣ v i) : ¬ m ∣ x i := by
    intro ha
    have hh := ((hres hd i).dvd_iff (dvd_refl m)).mp ha
    apply h
    rw [← Int.toNat_of_nonneg (hv.pos i).le]
    exact_mod_cast hh
  have hodd : ∃ i, ¬ 2 ∣ x i := by
    obtain ⟨i,hi⟩ := hg.not_all_dvd (by decide : 1 < 2)
    exact ⟨i, notdvd (dvd_mul_of_dvd_right (by decide : 2 ∣ 2^16) p) i hi⟩
  have hn (i) : ¬ p ∣ x i := notdvd (dvd_mul_right _ _) i (havoid i)
  obtain ⟨m,hd,hm,h⟩ := hex x (fun i => Nat.mod_lt _ htop) hn hodd
  exact hf (closed_forces_win h₁ h₂ he hv hg hm (hres hd) h)

theorem stage_of_exhaustion (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hex : ∀ p ∈ moduli k, Exhausted k p) : Stage k := by
  apply primitive_reduction (by omega)
  intro v hv hg
  by_contra hf
  obtain ⟨p,hp,havoid⟩ := failure_prime h₁ h₂ he hv hg hf
  have hp' : 1 < p := (valid_moduli h₁ h₂).2.2.2 p hp
  exact exhaustion_impossible h₁ h₂ he hv hg hf hp' havoid (hex p hp)

theorem stages_of_sieve (h : Sieve) (k : ℕ) (h₁ : 0 < k) (h₂ : k ≤ 9) : Stage k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he : Earlier k := fun j hj hj' => ih j hj' hj (by omega)
    by_cases hk : k = 1
    · subst k
      exact stage_one
    by_cases hk' : k = 2
    · subst k
      exact stage_two he
    have h₃ : 3 ≤ k := by omega
    exact stage_of_exhaustion h₃ h₂ he (h k h₃ h₂)

theorem target_of_sieve (h : Sieve) : Target :=
  target_of_stage_nine (stages_of_sieve h 9 (by decide) le_rfl)

end Nine
