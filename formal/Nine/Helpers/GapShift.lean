import Nine.Helpers.Grids

/-!
# Protecting eight speeds while moving the ninth

The eight protected rows have the earlier threshold 2/17.
Their permissible loss at the nine-speed threshold is 1/153.
-/

namespace Nine

/-- The eight-speed exception would contain d, 2d and 3d. -/
private theorem protected_eligible {v : Fin 9 → ℤ} (hv : Eligible v) (i : Fin 9) :
    Eligible (fun r : Fin 8 => v (i.succAbove r)) := by
  refine ⟨fun _ => hv.pos _, hv.inj.comp Fin.succAbove_right_injective, ?_, ?_⟩
  · rintro _ ⟨d, hd, _, hall⟩
    obtain ⟨r, hr⟩ := hall 1 (by decide) (by decide)
    obtain ⟨s, hs⟩ := hall 2 (by decide) (by decide)
    obtain ⟨t, ht⟩ := hall 3 (by decide) (by decide)
    rw [abs_of_pos (hv.pos _)] at hr hs ht
    have hrs : i.succAbove r ≠ i.succAbove s := by
      intro h
      rw [h] at hr
      omega
    have hrt : i.succAbove r ≠ i.succAbove t := by
      intro h
      rw [h] at hr
      omega
    have hst : i.succAbove s ≠ i.succAbove t := by
      intro h
      rw [h] at hs
      omega
    apply hv.nine rfl _ _ _ hrs hrt hst 1 1 (-1) (by decide) (by decide) (by decide)
    omega
  · intro h
    omega

/-- For an arbitrary representative measured from an integer, both endpoints
of the forbidden arc have to be respected. -/
private theorem gap_arc {a : ℝ} {z : ℤ}
    (hl : 1/9 ≤ |a - (z : ℝ)|) (hu : |a - (z : ℝ)| ≤ 8/9) :
    1/9 ≤ ‖(a : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  by_contra! h
  have hd : |(round a : ℝ) - z| < 1 := by
    apply (abs_sub_le _ a _).trans_lt
    rw [abs_sub_comm (round a : ℝ) a]
    linarith
  have hz : |round a - z| < (1 : ℤ) := by exact_mod_cast hd
  have := abs_lt.mp hz
  have he : round a = z := by omega
  rw [he] at h
  exact h.not_ge hl

/-- Stop at the first crossing of 1/9. The step size is at most 1/2,
so the total is still below 7/9. -/
private theorem gap_crossing {b : ℝ} {j : ℕ}
    (hb : b ≤ 1/2) (hj : 1/9 ≤ (j : ℝ) * b) :
    ∃ k ≤ j, 1/9 ≤ (k : ℝ) * b ∧ (k : ℝ) * b ≤ 7/9 := by
  induction j with
  | zero => norm_num at hj
  | succ j ih =>
    by_cases h : 1/9 ≤ (j : ℝ) * b
    · obtain ⟨k,hk,hl,hu⟩ := ih h
      exact ⟨k, Nat.le.step hk, hl, hu⟩
    · refine ⟨j+1, le_rfl, hj, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

/-- Either the initial phase works or one of the two directions reaches
the target. The sign is allowed to depend on the initial phase. -/
private theorem gap_reach {a b : ℝ} {j : ℕ}
    (hj : 1/9 ≤ (j : ℝ) * ‖(b : UnitAddCircle)‖) :
    ∃ n : ℤ, n.natAbs ≤ j ∧ 1/9 ≤ ‖((a + (n : ℝ)*b : ℝ) : UnitAddCircle)‖ := by
  by_cases ha : 1/9 ≤ ‖(a : UnitAddCircle)‖
  · exact ⟨0, by simp, by simpa using ha⟩
  rw [UnitAddCircle.norm_eq] at ha hj
  obtain ⟨k,hk,hl,hu⟩ := gap_crossing (abs_sub_round b) hj
  let u := a - (round a : ℝ)
  let w := b - (round b : ℝ)
  have hkw : 1/9 ≤ |(k : ℝ)*w| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact hl
  have hor : 1/9 ≤ |u + (k : ℝ)*w| ∨ 1/9 ≤ |u - (k : ℝ)*w| := by
    by_contra! h
    obtain ⟨hp,hq⟩ := abs_lt.mp h.1
    obtain ⟨hr,hs⟩ := abs_lt.mp h.2
    exact hkw.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨n,hn,hgood⟩ : ∃ n : ℤ, n.natAbs = k ∧ 1/9 ≤ |u + (n : ℝ)*w| := by
    rcases hor with h|h
    · exact ⟨k, by simp, by simpa using h⟩
    · exact ⟨-(k : ℤ), by simp, by simpa [sub_eq_add_neg] using h⟩
  refine ⟨n, hn.le.trans hk, ?_⟩
  have he : a + (n : ℝ)*b - ((round a + n * round b : ℤ) : ℝ) = u + (n : ℝ)*w := by
    unfold u w
    push_cast
    ring
  apply gap_arc (z := round a + n * round b)
  · rwa [he]
  rw [he]
  apply (abs_add_le _ _).trans
  have hab : |(n : ℝ)| = (k : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hn
  rw [abs_mul, hab]
  unfold u w
  linarith

/-- A signed number of steps within the certified budget preserves a
protected coordinate. -/
private theorem gap_protect {a b : ℝ} {j : ℕ} {n : ℤ}
    (ha : 2/17 ≤ ‖(a : UnitAddCircle)‖) (hn : n.natAbs ≤ j)
    (hb : (j : ℝ) * ‖(b : UnitAddCircle)‖ ≤ 1/153) :
    1/9 ≤ ‖((a + (n : ℝ)*b : ℝ) : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq] at ha hb ⊢
  have h := ha.trans (round_le a (round (a + (n : ℝ)*b) - n * round b))
  have he : a - ((round (a + (n : ℝ)*b) - n * round b : ℤ) : ℝ) =
      a + (n : ℝ)*b - (round (a + (n : ℝ)*b) : ℝ) + -((n : ℝ)*(b - (round b : ℝ))) := by
    push_cast
    ring
  rw [he] at h
  have h' := h.trans (abs_add_le _ _)
  rw [abs_neg, abs_mul] at h'
  have hn' : |(n : ℝ)| ≤ (j : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hn
  have hl := (mul_le_mul_of_nonneg_right hn' (abs_nonneg _)).trans hb
  linarith

/-- The gap-shift terminal test for the nine-speed stage. -/
theorem gapShift_good {x : Fin 9 → ℕ} {m : ℕ}
    (he : Earlier 9) (hx : Eligible (fun i => (x i : ℤ))) (h : GapShift x m) :
    Wins (fun i => (x i : ℤ)) (goal 9) := by
  obtain ⟨s,hs,i,j,hi,hr⟩ := h
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hs
  let v := fun i => (x i : ℤ)
  let u : ℝ := (s : ℝ) / m
  have hnorm (r) : ‖(((v r : ℝ)*u) : UnitAddCircle)‖ = (foldedRow x m s r : ℝ)/m := by
    dsimp [u,v,foldedRow,folded]
    rw [Int.cast_natCast, ← mul_div_assoc, ← Nat.cast_mul,
      UnitAddCircle.norm_eq, abs_sub_round_div_natCast_eq]
  have hstep : 1/9 ≤ (j : ℝ) * ‖(((v i : ℝ)*u) : UnitAddCircle)‖ := by
    rw [hnorm, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) hm]
    have hi' : (m : ℝ) ≤ 9 * (j : ℝ) * foldedRow x m s i := by exact_mod_cast hi
    linarith
  obtain ⟨t,ht⟩ := he 8 (by decide) (by decide) _ (protected_eligible hx i)
  obtain ⟨n,hn,hgood⟩ := gap_reach (a := (v i : ℝ)*t) hstep
  have hg : goal 9 = (1 : ℝ)/9 := by norm_num [goal, numer, denom]
  rw [hg]
  refine ⟨t + (n : ℝ)*u, fun r => ?_⟩
  change 1/9 ≤ ‖(((v r : ℝ)*(t + (n : ℝ)*u)) : UnitAddCircle)‖
  rw [mul_add, mul_left_comm _ (n : ℝ) u]
  by_cases hri : r = i
  · subst r
    exact hgood
  apply gap_protect _ hn
  · rw [hnorm, ← mul_div_assoc, div_le_div_iff₀ hm (by norm_num)]
    have hr' : 153 * (j : ℝ) * foldedRow x m s r ≤ (m : ℝ) := by exact_mod_cast hr r hri
    linarith
  · obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq hri
    have hg8 : goal 8 = (2 : ℝ)/17 := by norm_num [goal, numer, denom]
    rw [← hg8]
    exact ht q

/-- A convenience constructor for the particular eight-small-residue case. -/
theorem GapShift.of_eight {x : Fin 9 → ℕ} {m s j : ℕ} {i : Fin 9}
    (hs : s < m) (hi : m ≤ 9 * j * foldedRow x m s i)
    (hb : 8 * 153 * j ≤ m) (hr : ∀ r, r ≠ i → foldedRow x m s r ≤ 8) :
    GapShift x m := by
  refine ⟨s,hs,i,j,hi,fun r hri => ?_⟩
  calc
    _ ≤ 153 * j * 8 := Nat.mul_le_mul_left _ (hr r hri)
    _ = 8 * 153 * j := by ring
    _ ≤ m := hb

/-- Choose the largest step budget certified by a common residue bound b.
With b = 8, the budget reduces to m / 1224. -/
theorem GapShift.of_bound {x : Fin 9 → ℕ} {m s b : ℕ} {i : Fin 9}
    (hs : s < m)
    (hi : m ≤ 9 * (m / (153*b)) * foldedRow x m s i)
    (hr : ∀ r, r ≠ i → foldedRow x m s r ≤ b) : GapShift x m := by
  refine ⟨s,hs,i,m / (153*b),hi,fun r hri => ?_⟩
  calc
    _ ≤ 153 * (m / (153*b)) * b := Nat.mul_le_mul_left _ (hr r hri)
    _ = m / (153*b) * (153*b) := by ring
    _ ≤ m := Nat.div_mul_le_self _ _

/-- The terminal test is invariant under reindexing the input speeds. -/
theorem GapShift.reindex {x : Fin 9 → ℕ} {m : ℕ} (h : GapShift x m)
    (σ : Equiv.Perm (Fin 9)) : GapShift (x ∘ σ) m := by
  obtain ⟨s,hs,i,j,hi,hr⟩ := h
  refine ⟨s,hs,σ.symm i,j,?_,fun r hri => ?_⟩
  · simpa only [foldedRow, Function.comp_apply, Equiv.apply_symm_apply] using hi
  · exact hr (σ r) (fun hsi => hri (σ.injective (hsi.trans (σ.apply_symm_apply i).symm)))

/-- Transport a certificate on the residual row back to the speeds. -/
theorem GapShift.congr {x y : Fin 9 → ℕ} {m : ℕ} (h : GapShift x m)
    (hr : ∀ i, x i ≡ y i [MOD m]) : GapShift y m := by
  obtain ⟨s,hs,i,j,hi,hrest⟩ := h
  have he (r) : foldedRow x m s r = foldedRow y m s r := by
    have hmod : x r * s % m = y r * s % m := (hr r).mul_right s
    simp only [foldedRow, folded, hmod]
  refine ⟨s,hs,i,j,?_,fun r hri => ?_⟩
  · rwa [← he]
  · rw [← he]
    exact hrest r hri

/-- Signed-speed version using the modular hypotheses of the sieve. -/
theorem gapShift_forces_win {x : Fin 9 → ℕ} {m : ℕ} {v : Fin 9 → ℤ}
    (he : Earlier 9) (hv : Eligible v)
    (hr : ∀ i, x i ≡ (v i).toNat [MOD m])
    (h : GapShift x m) : Wins v (goal 9) := by
  have hp : Eligible (fun i => ((v i).toNat : ℤ)) := by rwa [abs_toNat hv.pos]
  have hw := gapShift_good he hp (h.congr hr)
  rwa [abs_toNat hv.pos] at hw

end Nine
