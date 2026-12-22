import Nine.Helpers.Coalescence
import Nine.Helpers.Grids

namespace Nine

variable {k : ℕ} {v : Fin k → ℤ} {d : ℕ}

theorem Primitive.not_all_dvd (hg : Primitive v) (hd : 1 < d) :
    ∃ i, ¬ (d : ℤ) ∣ v i := by
  by_contra! h
  have hdv : d ∣ 1 := by exact_mod_cast hg d h
  exact hd.ne' (Nat.eq_one_of_dvd_one hdv)

theorem goal_mono {j : ℕ} (hj : 0 < j) (hlt : j < k)
    (h₁ : 2 ≤ k) (h₂ : k ≤ 9) : goal k ≤ goal j := by
  interval_cases k <;> interval_cases j <;> norm_num [goal, numer, denom]

/-- The multiples of d form a strict subfamily for a primitive tuple.
The one possible eight-speed exception already has the nine-speed threshold. -/
theorem earlier_multiples (h₁ : 2 ≤ k) (h₂ : k ≤ 9)
    (he : Earlier k) (hv : Eligible v) (hg : Primitive v) (hd : 1 < d) :
    ∃ t : ℝ, ∀ i, (d : ℤ) ∣ v i → goal k ≤ ‖(((v i : ℝ) * t) : UnitAddCircle)‖ := by
  classical
  let T := Finset.univ.filter fun i => (d : ℤ) ∣ v i
  let S := T.image v
  have mem (i) (hi : (d : ℤ) ∣ v i) : v i ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have hp : ∀ x ∈ S, 0 < x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hv.pos i
  have hlt : S.card < k := by
    apply lt_of_le_of_lt Finset.card_image_le
    have hsub : T ⊂ Finset.univ := by
      obtain ⟨i,hi⟩ := hg.not_all_dvd hd
      refine ⟨Finset.subset_univ _, fun h => hi ?_⟩
      exact (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
    simpa using Finset.card_lt_card hsub
  by_cases hs : S.Nonempty
  · by_cases h8 : S.card = 8 ∧ Consecutive (fun i : S => i.val)
    · have hk : k = 9 := by omega
      have hgoal : goal k = 1/9 := by norm_num [goal, hk, numer, denom]
      obtain ⟨t,ht⟩ := h8.2.wins
      rw [hgoal]
      exact ⟨t, fun i hi => ht ⟨_,mem i hi⟩⟩
    · obtain ⟨t,ht⟩ := earlier_set he hs hlt h₂ hp (fun h hh => h8 ⟨h,hh⟩)
      have hc : 0 < S.card := Finset.card_pos.mpr hs
      exact ⟨t, fun i hi => (goal_mono hc hlt h₁ h₂).trans (ht _ (mem i hi))⟩
  exact ⟨0, fun i hi => (hs ⟨_, mem i hi⟩).elim⟩

theorem solve_shift (h₁ : 2 ≤ k) (h₂ : k ≤ 9)
    (he : Earlier k) (hv : Eligible v) (hg : Primitive v) (hd : 1 < d)
    (hc : (∑ i, shiftCost (numer k) (denom k) d (v i)) < d) :
    Wins v (goal k) :=
  wins_of_shift (numer_pos k) (denom_pos k) (by omega)
    (earlier_multiples h₁ h₂ he hv hg hd) hc

theorem shiftCost_congr {a b x y : ℕ} (h : x ≡ y [MOD d]) :
    shiftCost a b d x = shiftCost a b d y := by
  have hdiv : ((d : ℤ) ∣ (x : ℤ)) ↔ (d : ℤ) ∣ (y : ℤ) :=
    (Int.natCast_modEq_iff.mpr h).dvd_iff
  have he : d.gcd x = d.gcd y := by rw [Nat.gcd_comm, h.gcd_eq, Nat.gcd_comm]
  simp only [shiftCost, Int.natAbs_natCast, hdiv, he]

end Nine
