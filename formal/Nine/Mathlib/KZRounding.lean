import Nine.Mathlib.KZSpan
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Approximate any point in a prefix by a point of the line plus an integer
vector. The errors occur in orthogonal directions, so their squares add. -/

namespace Nine.KZ
open Finset
variable {d r : ℕ} {v : Fin (d+1) → ℤ} {w : Fin d → Fin (d+1) → ℤ}
variable {u : Fin d → Fin (d+1) → ℚ} {l : Fin d → ℚ}

theorem sum_below (hr : r ≤ d) (f : Fin d → ℝ) :
    ∑ j ∈ below d r, f j = ∑ i : Fin r, f (Fin.castLE hr i) := by
  symm
  apply sum_of_injOn (Fin.castLE hr) (Fin.castLE_injective hr).injOn
  · exact fun i _ => mem_below.mpr i.isLt
  · intro j hj h
    exact (h ⟨⟨j.val, mem_below.mp hj⟩, mem_univ _, Fin.ext rfl⟩).elim
  exact fun _ _ => rfl

private theorem sq_formula {e u : Fin (d+1) → ℝ} (h : ∑ i, e i * u i = 0) (a : ℝ) :
    ∑ i, (e i + a * u i)^2 = (∑ i, (e i)^2) + a^2 * ∑ i, (u i)^2 := by
  calc
    _ = ∑ i, ((e i)^2 + (2*a)*(e i * u i) + a^2 * (u i)^2) := by
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,h,mul_zero,add_zero]

private theorem round_sq (a : ℝ) : 4 * (a - round a)^2 ≤ 1 := by
  have h := sq_le_sq.mpr (by simpa using abs_sub_round a : |a - round a| ≤ |(1:ℝ)/2|)
  linarith only [h]

theorem Spec.approx (hs : Spec v w u l) (hr : r ≤ d) (x : Fin (d+1) → ℝ)
    (hx : Span v u r x) :
    ∃ (t : ℝ) (z : Fin (d+1) → ℤ) (e : Fin (d+1) → ℝ),
      (∀ i, x i = (v i : ℝ) * t + z i + e i) ∧
      (∀ j : Fin d, r ≤ j.val → (∑ i, e i * (u j i : ℝ)) = 0) ∧
      4 * (∑ i, (e i)^2) ≤ ∑ j ∈ below d r, (l j : ℝ) := by
  induction r generalizing x with
  | zero =>
    obtain ⟨a,b,h⟩ := hx
    refine ⟨a,fun _ => 0,fun _ => 0,fun i => ?_,by simp,by simp [below]⟩
    simpa [below, mul_comm] using h i
  | succ r ih =>
    have hrd : r < d := hr
    let j : Fin d := ⟨r,hrd⟩
    obtain ⟨a,f,hf,he⟩ := hx.strip hrd
    obtain ⟨g,hg,htr⟩ := hs.triangular j
    let n := round a
    let b := a - (n:ℝ)
    obtain ⟨t,z,e,ht,ho,hb⟩ := ih hrd.le _ (hf.plus (hg.times (-(n:ℝ))))
    refine ⟨t,fun i => z i + n * w j i,fun i => e i + b * (u j i : ℝ),?_,?_,?_⟩
    · intro i
      have hi : f i + g i * (-(n:ℝ)) = (v i : ℝ) * t + z i + e i := ht i
      change x i = (v i : ℝ)*t + ((z i+n*w j i : ℤ) : ℝ) + (e i + b * (u j i : ℝ))
      rw [he,Int.cast_add,Int.cast_mul,htr]
      change f i + a * (u j i : ℝ) = _
      unfold b
      linarith only [hi]
    · intro k hk
      have hne : j ≠ k := fun h => by
        have : k.val = r := congrArg Fin.val h.symm
        omega
      have he' : ∑ i, (u j i : ℝ) * (u k i : ℝ) = 0 := by
        exact_mod_cast hs.orth j k hne
      simp only [add_mul, mul_assoc, sum_add_distrib, ho k (by omega : r ≤ k.val),
        ← mul_sum, he', mul_zero, add_zero]
    · have he' : ∑ i, (u j i : ℝ)^2 = (l j : ℝ) := by exact_mod_cast (hs.len j).symm
      have hp : 0 < (l j : ℝ) := by exact_mod_cast hs.pos j
      have hbb : 4*b^2*(l j:ℝ) ≤ l j := (mul_le_of_le_one_left hp.le (round_sq a))
      rw [sq_formula (u:=fun i => (u j i:ℝ)) (ho j le_rfl),he',
        below_succ hrd, sum_insert (by simp)]
      change 4 * ((∑ i, e i ^ 2) + b^2*(l j:ℝ)) ≤ (l j:ℝ) + _
      linarith only [hb,hbb]

end Nine.KZ
