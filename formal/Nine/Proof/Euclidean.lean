import Nine.Helpers.Energy
import Nine.Mathlib.KZBasis
import Nine.Mathlib.RatioProduct

/-! The Euclidean bound retains the orthogonality of the approximation
errors. Use a single integer denominator for all seven induction steps. -/

namespace Nine
open Finset

def common : ℕ := 42840

def ticks (k : ℕ) := common * numer k / denom k

def gapSquared (k r : ℕ) := 4 * (ticks (k-r) - ticks k)^2

def growth (k : ℕ) := ∏ i ∈ range (k-1), (gapSquared k (i+1) - gapSquared k i)

def powerLimit (k : ℕ) := (common^2)^(k-1)

variable {k r : ℕ} {v : Fin k → ℤ}

theorem gap_value (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (hr : r < k) :
    (gapSquared k r : ℝ) = (common:ℝ)^2 * (4 * (goal (k-r) - goal k)^2) := by
  interval_cases k <;> interval_cases r <;>
    norm_num [gapSquared,ticks,common,goal,numer,denom]

theorem gap_ratio (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (hr : r < k-1) :
    gapSquared k r < gapSquared k (r+1) ∧
      7 * gapSquared k r ≤ 3 * gapSquared k (r+1) := by
  interval_cases k <;> interval_cases r <;> decide +kernel

theorem square_sum_cast (hv : Eligible v) :
    ((∑ i, (v i).natAbs^2 : ℕ) : ℝ) = ∑ i, (v i : ℝ)^2 := by
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow,← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (hv.pos i)]

theorem energy_bound (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k) (hv : Eligible v)
    (hg : Primitive v) (hf : ¬ Wins v (goal k)) :
    growth k * (∑ i, (v i).natAbs^2) ≤ powerLimit k := by
  cases k with
  | zero => omega
  | succ d =>
    obtain ⟨w,u,l,hs⟩ := KZ.exists_basis v hv.pos hg
    let b (j : Fin d) : ℝ := (common:ℝ)^2 * l j
    let s (r : ℕ) : ℝ := gapSquared (d+1) r
    have hpos (j) : 0 < b j := by
      have hp : (0:ℝ) < l j := by exact_mod_cast hs.pos j
      unfold b common
      positivity
    have hinc (i) (hi : i < d) : s i < s (i+1) :=
      Nat.cast_lt.mpr (gap_ratio h₁ h₂ hi).1
    have hstep (i) (hi : i < d) : 7 * s i ≤ 3 * s (i+1) := by
      unfold s
      exact_mod_cast (gap_ratio h₁ h₂ hi).2
    have hrati (i j : Fin d) (hj : i.val+1 = j.val) : 3 * b i ≤ 4 * b j := by
      have h : (3:ℝ)*l i ≤ 4*l j := by exact_mod_cast hs.ratio i j hj.symm
      unfold b
      rw [mul_left_comm,mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    have hlow (r) (hr : r ≤ d) : s r ≤ ∑ i : Fin r, b (Fin.castLE hr i) := by
      unfold s b
      rw [gap_value h₁ h₂ (by omega : r < d+1),← mul_sum]
      exact mul_le_mul_of_nonneg_left (energy_lower h₁ h₂ he hv hf hs hr) (sq_nonneg _)
    have heq := ratio_product b s (by simp [s,gapSquared]) hpos hinc hstep hrati hlow
    have hgrowth : (growth (d+1) : ℝ) = ∏ i ∈ range d, (s (i+1)-s i) := by
      rw [growth,Nat.add_sub_cancel,Nat.cast_prod]
      apply prod_congr rfl
      intro i hi
      exact Nat.cast_sub (gap_ratio h₁ h₂ (mem_range.mp hi)).1.le
    have hdet : (∑ i, (v i:ℝ)^2) * ∏ j, (l j : ℝ) = 1 := by exact_mod_cast hs.prod
    have hprod : (∏ j, b j) =
        ((common:ℝ)^2)^d * ∏ j, (l j:ℝ) := by
      simp [b,prod_mul_distrib]
    have hreal : ((growth (d+1) * (∑ i, (v i).natAbs^2) : ℕ) : ℝ) ≤
        (powerLimit (d+1):ℝ) := by
      rw [Nat.cast_mul, square_sum_cast hv, hgrowth, powerLimit, Nat.add_sub_cancel,
        Nat.cast_pow, Nat.cast_pow]
      apply le_trans (mul_le_mul_of_nonneg_right heq (sum_nonneg fun i _ => sq_nonneg _))
      rw [hprod,mul_assoc,mul_comm (∏ j, (l j:ℝ)), hdet, mul_one]
    exact_mod_cast hreal

end Nine
