import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A product comparison from partial sums of two lists of positive numbers. -/

namespace Nine

open Finset

private theorem weighted_initial_sums (n : ℕ) (f w : ℕ → ℝ)
    (h : ∀ r ≤ n, 0 ≤ ∑ i ∈ range r, f i)
    (hw : ∀ i j, i < j → j < n → w j ≤ w i)
    (z : ℝ) (hz : ∀ i < n, z ≤ w i) :
    z * (∑ i ∈ range n, f i) ≤ ∑ i ∈ range n, w i * f i := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ w n * (∑ i ∈ range (n+1), f i) :=
        mul_le_mul_of_nonneg_right (hz n (by omega)) (h _ le_rfl)
      _ ≤ _ := by
        have hh := ih (fun r hr => h _ (by omega)) (fun i j hi hj => hw i j hi (by omega))
          (w n) (fun i hi => hw i n hi (by omega))
        rw [sum_range_succ,sum_range_succ, mul_add]
        exact add_le_add_left hh _

/-- Suppose each initial sum of b is at least that of a and b is nondecreasing.
Abel summation with weights 1/b and the log tangent inequality compare products. -/
theorem product_of_partial_sums {n : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ i < n, 0 < a i) (hb : ∀ i < n, 0 < b i)
    (hmono : ∀ i j, i < j → j < n → b i ≤ b j)
    (hs : ∀ r ≤ n, (∑ i ∈ range r, a i) ≤ ∑ i ∈ range r, b i) :
    (∏ i ∈ range n, a i) ≤ ∏ i ∈ range n, b i := by
  have hw := weighted_initial_sums n (fun i => b i - a i) (fun i => 1 / b i)
    (fun r hr => by rw [sum_sub_distrib]; exact sub_nonneg.mpr (hs r hr))
    (fun i j hi hj => one_div_le_one_div_of_le (hb i (by omega)) (hmono i j hi hj))
    0 (fun i hi => by have := hb i hi; positivity)
  rw [zero_mul] at hw
  have hpos (i) (hi : i ∈ range n) : 0 < a i / b i :=
    div_pos (ha i (mem_range.mp hi)) (hb i (mem_range.mp hi))
  have hl : Real.log (∏ i ∈ range n, a i / b i) ≤ 0 := by
    rw [Real.log_prod (fun i hi => (hpos i hi).ne')]
    apply le_trans _ (neg_nonpos.mpr hw)
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro i hi
    apply (Real.log_le_sub_one_of_pos (hpos i hi)).trans
    have hp := hb i (mem_range.mp hi)
    apply le_of_eq
    field_simp
    ring
  have hprod := (Real.log_nonpos_iff (prod_pos hpos).le).mp hl
  rw [prod_div_distrib,div_le_one (prod_pos (fun i hi => hb i (mem_range.mp hi)))] at hprod
  exact hprod

end Nine
