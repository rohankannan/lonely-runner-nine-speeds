import Nine.Definitions.Stages
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.IntervalCases

/-! All numerical product bounds and coprimality checks are evaluated by Lean's kernel. -/

namespace Nine

def moduli : ℕ → List ℕ
  | 3 => [11, 13, 17, 19, 23]
  | 4 => [11, 13, 17, 19, 23, 29, 31, 37, 41]
  | 5 => [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
  | 6 => [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107]
  | 7 => [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]
  | 8 => [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
      193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]
  | 9 => [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
      193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
      283, 293, 307, 311, 313, 317, 331, 337, 347, 349]
  | _ => []

/-- The moduli in the table are primes. Only pairwise coprimality is needed
to prove that at least one divides none of the speeds. -/
def coprimeCheck : List ℕ → Bool
  | [] => true
  | p :: ps => (Nat.gcd p ps.prod == 1) && coprimeCheck ps

theorem coprimeCheck.dvd {ps : List ℕ} {D : ℕ}
    (hc : coprimeCheck ps = true) (hd : ∀ p ∈ ps, p ∣ D) : ps.prod ∣ D := by
  induction ps with
  | nil => exact one_dvd _
  | cons p ps ih =>
    rw [coprimeCheck, Bool.and_eq_true, beq_iff_eq] at hc
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc.1 (hd p (by simp))
      (ih hc.2 fun q hq => hd q (List.mem_cons_of_mem p hq))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem valid_moduli {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 9) :
    0 < scale k ∧ coprimeCheck (moduli k) = true ∧
    (scale k ^ (k - 1)) ^ k < (moduli k).prod ∧
    ∀ p ∈ moduli k, 1 < p := by
  interval_cases k <;> decide +kernel

end Nine
