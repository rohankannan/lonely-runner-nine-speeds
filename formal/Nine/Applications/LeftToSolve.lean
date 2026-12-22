import Nine.Proof.Eight
import Nine.Helpers.Basic
import Nine.Helpers.Endpoints
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic

/-!
Two eight-speed steps from the Lonely Runner reductions at Left to Solve.

The propositions below come from Open Math Agents, credited to @Pampasgras
and @Oceanswave. They appear here as theorem statements in a new namespace.
The proofs use this project's eight-speed bound. See THIRD_PARTY.md for sources.
-/

namespace Nine.LeftToSolve

/-- All eight distinct positive integer speeds have an exact modular witness.
The conclusion needs neither a height bound nor restrictions on divisibility. -/
theorem eight_modular (w : Fin 8 → ℕ) (hp : ∀ i, 0 < w i) (hs : StrictMono w) :
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q := by
  have win : Wins (fun i => (w i : ℤ)) ((1 : ℝ) / 9) := by
    by_cases h : Consecutive (fun i => (w i : ℤ))
    · exact h.wins
    · have e : Eligible (fun i => (w i : ℤ)) := by
        refine ⟨fun i => by exact_mod_cast hp i, ?_, fun _ => h, ?_⟩
        · intro i j hij
          change (w i : ℤ) = (w j : ℤ) at hij
          exact hs.injective (by exact_mod_cast hij)
        · intro h9
          omega
      exact (stage_eight _ e).mono (by norm_num [goal, numer, denom])
  obtain ⟨t, ht⟩ := win
  have hg : Good w t := by
    intro i
    rw [dist_zero_right]
    simpa only [Int.cast_natCast] using ht i
  obtain ⟨i, k, hk, hend⟩ := good_left_endpoint hp hg
  have hq : 0 < 9 * w i := Nat.mul_pos (by decide) (hp i)
  refine ⟨9 * w i, 9 * k + 1, hq, by omega, fun j => ?_⟩
  have h := (good_div_iff hq).mp hend j
  rw [Nat.mul_comm (w j)] at h
  have hr := Nat.mod_lt ((9 * k + 1) * w j) hq
  omega

/-- Left to Solve · LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H1 -/
theorem reduction_one :
    ∀ (w : Fin 8 → ℕ),
    (∀ i : Fin 8, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin 8, 9 ∣ w i) →
    (∃ i j : Fin 8, i.val + 1 = j.val ∧ j.val + 1 < 8 ∧ 7 * w j < 16 * w i) →
    (∀ i : Fin 8, w i ≤ 8 ^ 16) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q := by
  intro w hp hs _ _ _ _
  exact eight_modular w hp hs

/-- Left to Solve · LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2 -/
theorem reduction_two :
    ∀ (w : Fin 8 → ℕ),
    (∀ i : Fin 8, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 8, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 9 → ∃ i : Fin 8, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 8 => q ∣ w i)).card ≤ 5) →
    (∀ q : ℕ, Nat.Prime q → 7 ≤ q → (Finset.univ.filter (fun i : Fin 8 => q ∣ w i)).card ≤ 4) →
    (∃ i j : Fin 8, i.val + 1 = j.val ∧ j.val + 1 < 8 ∧ 7 * w j < 16 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 8)).powerset.erase ∅, S.gcd w) ≤ 36 ^ 7 →
    (Finset.univ.filter fun i : Fin 8 => 2 ∣ w i).card ≤ 6 →
    (∑ i : Fin 8, w i) + 247 ≤ 36 ^ 7 →
    (∀ q : ℕ, 1 ≤ q → q ≤ 24 → ∀ a : ℕ,
      ∃ i : Fin 8, 9 * ((a * w i) % q) < q ∨ 8 * q < 9 * ((a * w i) % q)) →
    ∃ a q : ℕ, 0 < q ∧ ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q := by
  intro w hp hs _ _ _ _ _ _ _ _ _ _
  obtain ⟨q, a, hq, _, hw⟩ := eight_modular w hp hs
  exact ⟨a, q, hq, hw⟩

end Nine.LeftToSolve
