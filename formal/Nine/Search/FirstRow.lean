import Nine.Compute.FirstRow
import Nine.Search.Branch
import Nine.Search.PositionBest

/-! Soundness of parity screening and first-odd normalization. -/
namespace Nine.Search

private theorem firstLoss (a : ℕ) : loss 9 2 a = a % 2 := by
  unfold loss
  rw [Nat.gcd_rec 2 a]
  rcases Nat.mod_two_eq_zero_or_one a with h|h <;> rw [h] <;> rfl

private theorem firstZero {r : List ℕ} (h : firstHasOdd r = false) :
    (r.map (loss 9 2)).sum = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [firstHasOdd, Bool.or_eq_false_iff] at h
    have ha : a % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with he|he
      · exact he
      · have e : Nat.beq (Nat.mod a 2) 1 = true := Nat.beq_eq.mpr he
        exact (Bool.noConfusion (e.symm.trans h.1))
    simp only [List.map_cons, List.sum_cons, firstLoss, ha, ih h.2, zero_add]

private theorem firstTail_eq (m u : ℕ) (r : List ℕ) :
    firstTail m u r = rescale m u r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [firstTail, ih, scoreFold_eq]
    rfl

/-- The inverse routine proposes a multiplier. The product test alone
certifies coprimality and the normalized coordinate, even at composite m. -/
private theorem firstUnit_ok {m a : ℕ} {k : ℕ → Bool} (hm : 0 < m)
    (h : firstUnit m a k = true) :
    ∃ u, Nat.Coprime u m ∧ folded m (a*u) = 1 ∧ k u = true := by
  cases a with
  | zero => simp [firstUnit] at h
  | succ b =>
    let u := inverse m b.succ
    change (Nat.beq (b.succ*u % m) 1 && k u) = true at h
    rw [Bool.and_eq_true, Nat.beq_eq] at h
    refine ⟨u, ?_, ?_, h.2⟩
    · apply Nat.eq_one_of_dvd_one
      rw [← h.1]
      exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right u m)).mpr
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u m) _)
    · have := Nat.mod_lt (b.succ*u) hm
      rw [folded,h.1]
      omega

/-- The continuation receives a scaled permutation with the chosen 1
removed. A successful early return certifies a total two-shift cost below 2. -/
private theorem firstAux_ok {m : ℕ} {check : List ℕ → Bool} {r : List ℕ}
    {pre : ℕ → List ℕ → List ℕ} (hm : 0 < m)
    (h : firstAux m check r pre = true) :
    (r.map (loss 9 2)).sum < 2 ∨
    ∃ u z, Nat.Coprime u m ∧ (rescale m u r).Perm (1::z) ∧
      check (1 :: pre u z) = true := by
  induction r generalizing pre with
  | nil => exact Or.inl (by decide)
  | cons a r ih =>
    rw [firstAux] at h
    cases he : Nat.beq (Nat.mod a 2) 0 with
    | true =>
      rw [he] at h
      rcases ih h with hsmall | ⟨u,z,hu,hp,hc⟩
      · left
        have ha : a % 2 = 0 := Nat.beq_eq.mp he
        simpa only [List.map_cons, List.sum_cons, firstLoss, ha, zero_add]
          using hsmall
      · right
        refine ⟨u,scoreFold m (a*u) :: z,hu,?_,hc⟩
        rw [scoreFold_eq]
        exact (hp.cons _).trans (List.Perm.swap _ _ _)
    | false =>
      rw [he] at h
      cases ho : firstHasOdd r with
      | false =>
        left
        simp only [List.map_cons, List.sum_cons, firstLoss, firstZero ho, add_zero]
        exact Nat.mod_lt a (by decide)
      | true =>
        rw [ho] at h
        obtain ⟨u,hu,h1,hc⟩ := firstUnit_ok hm h
        right
        refine ⟨u,firstTail m u r,hu,?_,hc⟩
        rw [firstTail_eq, ← h1]
        exact List.Perm.refl _

theorem firstRow_sound {m p : ℕ} {r : List ℕ} {check : List ℕ → Bool}
    (hm : 0 < m) (he : 2 ∣ m) (hd : m ∣ Nine.top p)
    (hc : ∀ row, check row = true → Safe 9 p m row)
    (h : firstRow m r check = true) : Safe 9 p m r := by
  unfold firstRow at h
  rcases firstAux_ok hm h with hsmall | ⟨u,z,hu,hp,hcheck⟩
  · have hs : shiftCheck 9 2 r = true := Nat.blt_eq.mpr hsmall
    exact (shiftCheck_sound hm (by decide) he hs).safe hd
  · intro x hi hr
    exact hc (1::z) hcheck x hi ((hr.rescale hm hu).perm hp)

end Nine.Search
