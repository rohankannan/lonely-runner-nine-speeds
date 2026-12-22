import Nine.Proof.Modulus

/-! Selected moduli for the Euclidean bound. In the last three rows some
small primes are replaced by larger primes with cheaper lifting trees. -/

namespace Nine

def compact (k : ℕ) : List ℕ :=
  match k with
  | 7 => [3, 5, 7, 8, 23, 31, 43, 47, 53, 59, 61, 67, 71, 79, 83, 97,
      101, 103, 107, 109]
  | 8 => [3, 5, 7, 8, 17, 23, 31, 41, 47, 59, 67, 71, 73, 79, 83, 89,
      97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]
  | 9 => [5, 7, 8, 9, 31, 43, 47, 53, 59, 61, 67, 71, 79, 83, 89, 97,
      101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
      167, 173, 179, 181, 191, 193, 197]
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem compact_enough {k : ℕ} (h₁ : 7 ≤ k) (h₂ : k ≤ 9) : LargeEnough k (compact k) := by
  interval_cases k <;> unfold LargeEnough <;> decide +kernel

def CompactDone (k : ℕ) := ∀ p ∈ compact k, Exhausted k p

theorem compact_stage {k : ℕ} (h₁ : 7 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hc : CompactDone k) : Stage k :=
  stage_of_large_enough (by omega) h₂ he (compact_enough h₁ h₂) hc

/-- Direct numerical consequences of the energy calculation. -/
theorem maximum_nine {v : Fin 9 → ℤ} (he : Earlier 9) (hv : Eligible v) (hg : Primitive v)
    (hf : ¬ Wins v (goal 9)) : ∀ i, (v i).natAbs ≤ 91402026 := by
  have heq := energy_bound (by decide) le_rfl he hv hg hf
  have hc : powerLimit 9 < growth 9 * 91402027^2 := by decide +kernel
  intro i
  by_contra! h
  have hi : 91402027^2 ≤ ∑ j, (v j).natAbs^2 :=
    (Nat.pow_le_pow_left h _).trans (Finset.single_le_sum (f:=fun j => (v j).natAbs^2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact hc.not_ge ((Nat.mul_le_mul_left _ hi).trans heq)

end Nine
