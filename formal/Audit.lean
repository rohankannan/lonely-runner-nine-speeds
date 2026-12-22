import Nine

/-!
An independent statement of the question. In particular the three indices
in the forbidden sum are pairwise different, and the distance inequality
is non-strict at both ends of the allowed arc.
-/

set_option autoImplicit false

theorem verified_question :
    ∀ v : Fin 9 → ℕ, (∀ i, 0 < v i) → Function.Injective v →
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i + v j ≠ v k) →
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i,
          (1 : ℝ) / 9 ≤ dist ((((v i : ℝ) * t) : UnitAddCircle)) 0 :=
  Nine.nine_runners

theorem verified_integer_form (v : Fin 9 → ℕ) (hp : ∀ i, 0 < v i)
    (hd : Function.Injective v)
    (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i + v j ≠ v k) :
    ∃ i, ∃ j : ℕ, j < v i ∧ ∀ h,
      let q := 9 * v i
      let r := (v h * (9*j+1)) % q
      q ≤ min r (q - r) * 9 :=
  Nine.arithmetic v ⟨hp,hd,hs⟩

#print axioms verified_question
#print axioms verified_integer_form
#print axioms Nine.answer
#print axioms Nine.nine_runners
#print axioms Nine.nine_speeds
#print axioms Nine.rational_witness
#print axioms Nine.arithmetic
#print axioms Nine.earliest_time
