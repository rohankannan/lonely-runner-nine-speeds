import Nine.Definitions.Stages
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Nine

variable {ι : Type} {v : ι → ℤ} {k : ℕ} {δ γ : ℝ}

theorem Wins.mono (h : Wins v γ) (hle : δ ≤ γ) : Wins v δ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun i => hle.trans (ht i)⟩

theorem Wins.mul_left (h : Wins v δ) {d : ℤ} (hd : d ≠ 0) :
    Wins (fun i => d * v i) δ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t / d, fun i => ?_⟩
  have hde : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have he : ((d * v i : ℤ) : ℝ) * (t / d) = (v i : ℝ) * t := by
    rw [Int.cast_mul]
    field_simp
  rw [he]
  exact ht i

theorem norm_abs_speed (n : ℤ) (t : ℝ) :
    ‖((((|n| : ℤ) : ℝ) * t) : UnitAddCircle)‖ =
      ‖(((n : ℝ) * t) : UnitAddCircle)‖ := by
  rcases le_total 0 n with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, Int.cast_neg, neg_mul, AddCircle.coe_neg, norm_neg]

theorem Eligible.sep {v : Fin k → ℤ} (h : Eligible v) : Separated v := by
  refine ⟨fun i => (h.pos i).ne', fun i j he => h.inj ?_⟩
  simpa only [abs_of_pos (h.pos _)] using he

theorem Consecutive.wins (h : Consecutive v) : Wins v (1/9) := by
  obtain ⟨d, hd, hc, _⟩ := h
  refine ⟨1 / (9 * (d : ℝ)), fun i => ?_⟩
  obtain ⟨a, ha, hb, he⟩ := hc i
  rw [← norm_abs_speed, he, Int.cast_mul]
  have heq : (a : ℝ) * d * (1 / (9 * (d : ℝ))) = a / 9 := by
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
  rw [heq, UnitAddCircle.norm_eq, abs_sub_round_eq_min, le_min_iff]
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a:ℝ) ≤ 8 := by exact_mod_cast hb
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  constructor <;> linarith

theorem Eligible.unscale {d : ℤ} {w : Fin k → ℤ} (hd : 0 < d)
    (h : Eligible (fun i => d * w i)) : Eligible w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact pos_of_mul_pos_right (h.pos i) hd.le
  · intro i j he
    exact h.inj (congrArg (d * ·) he)
  · rintro hk ⟨a, ha, ha₁, ha₂⟩
    apply h.eight hk
    refine ⟨a*d, mul_pos ha hd, ?_, ?_⟩
    · intro i
      obtain ⟨n,h₁,h₂,he⟩ := ha₁ i
      refine ⟨n,h₁,h₂,?_⟩
      rw [abs_mul, abs_of_pos hd, he]
      ring
    · intro n h₁ h₂
      obtain ⟨i, he⟩ := ha₂ n h₁ h₂
      refine ⟨i, ?_⟩
      rw [abs_mul, abs_of_pos hd, he]
      ring
  · intro hk i j l hij hil hjl a b c ha hb hc he
    apply h.nine hk i j l hij hil hjl a b c ha hb hc
    linear_combination d * he

theorem primitive_reduction (hk : 0 < k)
    (solve : ∀ v : Fin k → ℤ, Eligible v → Primitive v → Wins v (goal k)) :
    Stage k := by
  intro v hv
  let d := Finset.univ.gcd (fun i => (v i).natAbs)
  have hdiv (i : Fin k) : (d : ℤ) ∣ v i := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast (show d ∣ (v i).natAbs from Finset.gcd_dvd (Finset.mem_univ i))
  have hd : (0 : ℤ) < d := by
    have hn : (d : ℤ) ≠ 0 := by
      intro he
      have := hdiv ⟨0,hk⟩
      rw [he, zero_dvd_iff] at this
      exact (hv.pos _).ne' this
    omega
  let w (i : Fin k) := v i / d
  have hw (i : Fin k) : (d : ℤ) * w i = v i := Int.mul_ediv_cancel' (hdiv i)
  have hp : Primitive w := by
    intro a ha
    have had : (d : ℤ) * a ∣ d := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      apply Finset.dvd_gcd
      intro i _
      rw [Int.natAbs_dvd_natAbs, ← hw i]
      exact mul_dvd_mul_left _ (ha i)
    exact (mul_dvd_mul_iff_left hd.ne').mp (by simpa only [mul_one] using had : (d : ℤ)*a ∣ (d : ℤ)*1)
  have hfun : (fun i => (d : ℤ) * w i) = v := funext hw
  rw [← hfun] at hv ⊢
  exact (solve w (Eligible.unscale hd hv) hp).mul_left hd.ne'

theorem signed_of_admissible {v : Fin 9 → ℕ} (hv : Admissible v) :
    Eligible (fun i => (v i : ℤ)) := by
  refine ⟨fun i => by exact_mod_cast hv.1 i, fun i j he => hv.2.1 (by exact_mod_cast he),
    by simp, ?_⟩
  intro _ i j l hij hil hjl a b c ha hb hc
  have h₁ := hv.2.2 i j l hij hil hjl
  have h₂ := hv.2.2 i l j hil hij hjl.symm
  have h₃ := hv.2.2 j l i hjl hij.symm hil.symm
  have := hv.1 i
  have sg (x : ℤ) (h : |x| = 1) : x = 1 ∨ x = -1 := by
    rcases le_total 0 x with h' | h'
    · exact Or.inl ((abs_of_nonneg h').symm.trans h)
    rw [abs_of_nonpos h'] at h
    exact Or.inr (by omega)
  rcases sg a ha with rfl|rfl <;>
    rcases sg b hb with rfl|rfl <;>
    rcases sg c hc with rfl|rfl <;>
    simp only [one_mul, neg_mul] <;> omega

theorem target_of_stage_nine (h : Stage 9) : Target := by
  intro v hv
  obtain ⟨t,ht⟩ := h _ (signed_of_admissible hv)
  refine ⟨|t|, abs_nonneg _, fun i => ?_⟩
  have hi : (1:ℝ)/9 ≤ ‖(((v i : ℝ) * t) : UnitAddCircle)‖ := by
    simpa [goal, numer, denom] using ht i
  rw [dist_zero_right]
  rcases le_total 0 t with hl|hl
  · rwa [abs_of_nonneg hl]
  · rwa [abs_of_nonpos hl, mul_neg, AddCircle.coe_neg, norm_neg]

end Nine
