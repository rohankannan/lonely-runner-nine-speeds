import Nine.Proof.Product

/-! The smaller list also exploits moduli for which numerator one always works.
The original list and its independent C++ census are preserved separately. -/

namespace Nine

def reduced (k : ℕ) : List ℕ :=
  match k with
  | 3 => [3, 4, 11, 13, 19]
  | 4 => [3, 4, 5, 13, 17, 19, 23, 29, 37, 41]
  | 5 => [3, 4, 5, 11, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
  | 6 => [3, 4, 5, 7, 13, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89, 97, 101, 103, 107]
  | 7 => [3, 5, 7, 8, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
      71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 157,
      163]
  | 8 => [3, 5, 7, 8, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
      163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
      257, 263]
  | 9 => [5, 7, 8, 9, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
      163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
      257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem valid_reduced {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 9) :
    Suitable k (scale k ^ (k-1)) (reduced k) := by
  interval_cases k <;> unfold Suitable <;> decide +kernel

def RowDone (k : ℕ) := ∀ p ∈ reduced k, Exhausted k p

theorem row_step {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k) (hr : RowDone k) :
    Stage k :=
  stage_of_jobs h₁ h₂ he (box_height h₁ h₂) (valid_reduced h₁ h₂) hr

end Nine
