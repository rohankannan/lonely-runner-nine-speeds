import Nine.Helpers.Endpoints

namespace Nine

/-- There is no fixed upper bound on the speeds in this formulation. -/
def ArithmeticTarget : Prop := ∀ v : Fin 9 → ℕ, Admissible v →
  ∃ i, ∃ k : ℕ, k < v i ∧ Grid v (9 * k + 1) (9 * v i)

theorem target_iff_arithmetic : Target ↔ ArithmeticTarget :=
  ⟨fun h v hv => (exists_iff_endpoint hv.1).mp (h v hv),
   fun h v hv => (exists_iff_endpoint hv.1).mpr (h v hv)⟩

/-- A counterexample can be checked entirely in the natural numbers. -/
theorem disproof_of_obstruction (v : Fin 9 → ℕ) (hv : Admissible v)
    (block : ∀ i, ∀ k < v i, ¬ Grid v (9 * k + 1) (9 * v i)) :
    ¬ Target := by
  intro h
  obtain ⟨i, k, hk, hk'⟩ := target_iff_arithmetic.mp h v hv
  exact block i k hk hk'

theorem small_denominator {ι : Type} {v : ι → ℕ} {d : ℕ}
    (hd : 0 < d) (hd9 : d ≤ 9) (h : ∀ i, ¬ d ∣ v i) :
    Good v ((1 : ℕ) / (d : ℝ)) := by
  rw [good_div_iff hd]
  intro j
  rw [Nat.mul_one]
  have hm : v j % d ≠ 0 := mt Nat.dvd_of_mod_eq_zero (h j)
  have hm' := Nat.mod_lt (v j) hd
  omega

/-- The hypothesis of failure forces divisibility by every denominator up to nine. -/
theorem required_divisors {ι : Type} (v : ι → ℕ)
    (h : ¬ ∃ t : ℝ, 0 ≤ t ∧ Good v t) (d : ℕ) (hd : 0 < d) (hd9 : d ≤ 9) :
    ∃ i, d ∣ v i := by
  by_contra! h'
  exact h ⟨_, by positivity, small_denominator hd hd9 h'⟩

end Nine
