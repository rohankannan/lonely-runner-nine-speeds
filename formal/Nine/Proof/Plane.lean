import Nine.Helpers.MergeNine
import Nine.Helpers.Coalescence
import Nine.Helpers.Selection

/-! Consequences of the coalescence argument for all seven induction steps. -/

namespace Nine

variable {k : ℕ} {v : Fin k → ℤ}

theorem plane_bound (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k) (hv : Eligible v) :
    PlaneBound v (planeGoal k) :=
  plane_from_earlier merge_nine h₁ h₂ he hv

theorem failure_prime (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hv : Eligible v) (hg : Primitive v) (hf : ¬ Wins v (goal k)) :
    ∃ p ∈ moduli k, ∀ i, ¬ (p : ℤ) ∣ v i :=
  select_modulus h₁ h₂ hv hg (plane_bound h₁ h₂ he hv) hf

end Nine
