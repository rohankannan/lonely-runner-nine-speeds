import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Denominator-free arithmetic–geometric mean inequality for positive integers. -/

namespace Nine
open Finset

theorem amgm_nat {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 0 < a i) :
    k ^ k * (∏ i, a i) ≤ (∑ i, a i)^k := by
  let S := ∑ i, (a i : ℝ)
  have hp (i) : (0 : ℝ) < a i := Nat.cast_pos.mpr (ha i)
  have hs : 0 < S := sum_pos (fun i _ => hp i) ⟨⟨0,hk⟩,mem_univ _⟩
  let f (i) : ℝ := k * (a i : ℝ) / S
  have hf (i) : 0 < f i := by have := hp i; unfold f; positivity
  have he : ∑ i, f i = (k:ℝ) := by
    unfold f
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    rw [← div_eq_mul_inv]
    exact mul_div_cancel_right₀ _ hs.ne'
  have hlog : Real.log (∏ i, f i) ≤ 0 := by
    rw [Real.log_prod (fun i _ => (hf i).ne')]
    apply le_trans (sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hf i)))
    simp [sum_sub_distrib, he]
  have h := (Real.log_nonpos_iff (prod_pos (fun i _ => hf i)).le).mp hlog
  unfold f at h
  rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_const,
    card_univ,Fintype.card_fin,div_le_one (pow_pos hs k)] at h
  unfold S at h
  exact_mod_cast h

end Nine
