import Nine.Proof.Euclidean
import Nine.Mathlib.AMGM
import Nine.Proof.Exhaustion

/-! Compare the complete product of moduli with a bound for the product of
speeds. All arithmetic in the final comparison is on natural numbers. -/

namespace Nine
open Finset

def LargeEnough (k : ℕ) (ps : List ℕ) : Prop :=
  coprimeCheck ps = true ∧
    (powerLimit k)^k < (growth k * k)^k * ps.prod^2 ∧ ∀ p ∈ ps, 1 < p

variable {k : ℕ} {v : Fin k → ℤ} {ps : List ℕ}

theorem product_energy (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k) (hv : Eligible v)
    (hg : Primitive v) (hf : ¬ Wins v (goal k)) :
    (growth k * k)^k * (∏ i, (v i).natAbs)^2 ≤ (powerLimit k)^k := by
  have ham := amgm_nat (by omega : 0 < k) (fun i => (v i).natAbs^2)
    (fun i => Nat.pow_pos (Int.natAbs_pos.mpr (hv.sep.1 i)))
  rw [mul_pow, mul_assoc,← prod_pow]
  exact (Nat.mul_le_mul_left _ ham).trans (by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (energy_bound h₁ h₂ he hv hg hf) _)

theorem stage_of_large_enough (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hs : LargeEnough k ps) (hex : ∀ p ∈ ps, Exhausted k p) : Stage k := by
  apply primitive_reduction (by omega)
  intro v hv hg
  by_contra hf
  have hd : ps.prod ∣ ∏ i, (v i).natAbs := by
    apply coprimeCheck.dvd hs.1
    intro p h
    by_cases hdiv : ∃ i, (p : ℤ) ∣ v i
    · obtain ⟨i,hi⟩ := hdiv
      have hpi : p ∣ (v i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hi
      exact hpi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact (exhaustion_impossible h₁ h₂ he hv hg hf (hs.2.2 p h)
      (not_exists.mp hdiv) (hex p h)).elim
  have hpos : 0 < ∏ i, (v i).natAbs :=
    Finset.prod_pos fun i _ => Int.natAbs_pos.mpr (hv.sep.1 i)
  have hle := Nat.mul_le_mul_left ((growth k * k)^k)
    (Nat.pow_le_pow_left (Nat.le_of_dvd hpos hd) 2)
  exact hs.2.1.not_ge (hle.trans (product_energy h₁ h₂ he hv hg hf))

end Nine
