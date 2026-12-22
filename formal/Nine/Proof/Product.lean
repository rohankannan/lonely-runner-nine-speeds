import Nine.Search.Sound

/-!
A smaller product estimate. If all speeds were between H/g and H, the
slowest possible speed could be put at the lower endpoint while keeping
the fastest at or below the upper endpoint. Hence at least one speed
is less than H/g.
-/

namespace Nine

variable {k H : ℕ} {v : Fin k → ℤ}

/-- The threshold multiplied by 1 + gain is at most one. -/
def gain (k : ℕ) : ℕ := if k = 9 then 8 else if k = 8 then 7 else k

theorem gain_goal (h₁ : 3 ≤ k) (h₂ : k ≤ 9) :
    0 < goal k ∧ goal k * gain k ≤ 1 - goal k := by
  interval_cases k <;> norm_num [goal, gain, numer, denom]

theorem speed_product (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (hv : Eligible v)
    (hf : ¬ Wins v (goal k)) (hb : ∀ i, (v i).natAbs ≤ H) :
    gain k * (∏ i, (v i).natAbs) ≤ H^k := by
  have hpos (i) : (0:ℝ) < v i := by exact_mod_cast hv.pos i
  have habs (i) : ((v i).natAbs : ℝ) = v i := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos (hv.pos i)]
  have hupper (i) : (v i : ℝ) ≤ H := by
    rw [← habs]
    exact_mod_cast hb i
  have hH : (0:ℝ) < H := (hpos ⟨0,by omega⟩).trans_le (hupper _)
  obtain ⟨hδ,hg⟩ := gain_goal h₁ h₂
  have hslow : ∃ i, gain k * (v i).natAbs ≤ H := by
    by_contra! h
    apply hf
    refine ⟨goal k * gain k / (H : ℝ),fun i => ?_⟩
    have hlow : (H : ℝ) ≤ gain k * (v i : ℝ) := by
      rw [← habs]
      exact_mod_cast (h i).le
    have hleft : goal k ≤ (v i : ℝ) * (goal k * gain k / (H : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hH]
      linarith only [mul_le_mul_of_nonneg_left hlow hδ.le]
    have hright : (v i : ℝ) * (goal k * gain k / (H : ℝ)) ≤ 1 - goal k := by
      rw [← mul_div_assoc, div_le_iff₀ hH]
      have hnn : (0:ℝ) ≤ goal k * gain k := by positivity
      linarith only [mul_le_mul_of_nonneg_right (hupper i) hnn,
        mul_le_mul_of_nonneg_right hg hH.le]
    rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min,
      Int.fract_eq_self.mpr ⟨hδ.le.trans hleft, by linarith only [hδ,hright]⟩, le_min_iff]
    exact ⟨hleft,by linarith only [hright]⟩
  obtain ⟨j,hj⟩ := hslow
  let f (i : Fin k) := if i = j then gain k else 1
  have hone : (∏ i, f i) = gain k := by simp [f]
  rw [← hone, ← Finset.prod_mul_distrib]
  have hi (i : Fin k) : f i * (v i).natAbs ≤ H := by
    by_cases he : i = j
    · simpa [he,f] using hj
    simpa [f,he] using hb i
  simpa only [Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_pow_card Finset.univ _ _ (fun i _ => hi i)

def Height (k H : ℕ) : Prop :=
  ∀ v : Fin k → ℤ, Earlier k → Eligible v → Primitive v → ¬ Wins v (goal k) →
    ∀ i, (v i).natAbs ≤ H

theorem box_height (h₁ : 3 ≤ k) (h₂ : k ≤ 9) : Height k (scale k ^ (k-1)) :=
  fun _ he hv hg hf => speed_bound (valid_moduli h₁ h₂).1 hv.sep hg
    (plane_bound h₁ h₂ he hv) hf

def Suitable (k H : ℕ) (ps : List ℕ) : Prop :=
  coprimeCheck ps = true ∧ H^k < gain k * ps.prod ∧ ∀ p ∈ ps, 1 < p

theorem stage_of_jobs {ps : List ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hb : Height k H) (hps : Suitable k H ps) (hjobs : ∀ p ∈ ps, Exhausted k p) :
    Stage k := by
  apply primitive_reduction (by omega)
  intro v hv hg
  by_contra hf
  have hu := speed_product h₁ h₂ hv hf (hb v he hv hg hf)
  have hd : ps.prod ∣ ∏ i, (v i).natAbs := by
    apply coprimeCheck.dvd hps.1
    intro p h
    by_cases hdiv : ∃ i, (p : ℤ) ∣ v i
    · obtain ⟨i,hi⟩ := hdiv
      have hpi : p ∣ (v i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hi
      exact hpi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact (exhaustion_impossible h₁ h₂ he hv hg hf (hps.2.2 p h)
      (not_exists.mp hdiv) (hjobs p h)).elim
  have hpos : 0 < ∏ i, (v i).natAbs :=
    Finset.prod_pos fun i _ => Int.natAbs_pos.mpr (hv.sep.1 i)
  exact (not_lt.mpr ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hd)).trans hu)) hps.2.1

end Nine
