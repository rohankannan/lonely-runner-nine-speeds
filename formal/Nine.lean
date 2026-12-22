import Nine.Proof.Nine
import Nine.Proof.Conclusion
import Nine.Applications.FirstTime

/-!
Given nine distinct positive integer speeds, none of which is the sum of two distinct others, must there exist a time when all nine runners are simultaneously at least (1/9) of a lap from their common starting point on a circular track?
-/

namespace Nine

/-- The answer with the assumptions and the unit-circle distance expanded. -/
theorem nine_runners (v : Fin 9 → ℕ) (hp : ∀ i, 0 < v i) (hd : Function.Injective v)
    (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i + v j ≠ v k) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i,
      (1 : ℝ) / 9 ≤ dist ((((v i : ℝ) * t) : UnitAddCircle)) 0 :=
  answer.strict_time v ⟨hp,hd,hs⟩

/-- The same result for an unordered set. The case a = b is unrestricted. -/
theorem nine_speeds (s : Finset ℕ) (hc : s.card = 9) (hp : ∀ a ∈ s, 0 < a)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+b ∉ s) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ a ∈ s,
      (1 : ℝ) / 9 ≤ dist ((((a : ℝ) * t) : UnitAddCircle)) 0 :=
  answer.for_set s hc hp hs

/-- One may take a rational time (9k+1)/(9vᵢ) in the first unit of time. -/
theorem rational_witness (v : Fin 9 → ℕ) (hv : Admissible v) :
    ∃ i, ∃ k : ℕ, k < v i ∧ Good v (((9*k+1 : ℕ) : ℝ) / ↑(9 * v i : ℕ)) :=
  answer.endpoint v hv

theorem arithmetic : ArithmeticTarget := target_iff_arithmetic.mp answer

/-- An executable rational choice of the earliest time for the nine speeds. -/
theorem earliest_time (v : Fin 9 → ℕ) (hv : Admissible v) :
    0 < (FirstTime.solve v : ℝ) ∧ (FirstTime.solve v : ℝ) < 1 ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ Good v t} (FirstTime.solve v : ℝ) := by
  obtain ⟨h1,h2⟩ := FirstTime.solve_strict hv.1 (answer v hv)
  exact ⟨h1,h2,FirstTime.isLeast_of_exists hv.1 (answer v hv)⟩

end Nine
