import Nine.Helpers.Endpoints
import Mathlib.Data.Rat.Floor

/-!
# Finding the first time

This module is independent of the large finite proof. For a nonempty finite
family of positive integer speeds, it returns the first nonnegative time of
simultaneous 1/9 clearance or a value at least one if there is no such time.
The computation uses only rational comparisons and floors. The proofs of
minimality and completeness use the actual real circle metric.
-/
namespace Nine.FirstTime
open Finset

/-- Number of entering endpoints of one speed passed up to and including t. -/
def count (x : ℕ) (t : ℚ) : ℕ := ⌊(x : ℚ) * t + 8 / 9⌋₊

/-- Keep the current time if the runner is clear, or jump to its next entry. -/
def next (x : ℕ) (t : ℚ) : ℚ :=
  if (x : ℚ) * t + 1 / 9 ≤ (count x t : ℚ) then t
  else ((count x t : ℚ) + 1 / 9) / x

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The farthest of the proposed jumps. -/
def advance (v : ι → ℕ) (t : ℚ) : ℚ :=
  univ.sup' univ_nonempty (fun i => next (v i) t)

def loop (v : ι → ℕ) : ℕ → ℚ → ℚ
  | 0, t => t
  | n+1, t =>
      if 1 ≤ t then t else
      let u := advance v t
      if u = t then t else loop v n u

def solve (v : ι → ℕ) : ℚ := loop v ((∑ i, v i) + 1) 0

variable {t : ℚ} {u : ℝ} {v : ι → ℕ} {x : ℕ}

theorem entry_later (hx : 0 < x) (t : ℚ) :
    t < ((count x t : ℚ) + 1 / 9) / x := by
  apply (lt_div_iff₀ (by exact_mod_cast hx : (0 : ℚ) < x)).mpr
  unfold count
  linarith only [Nat.lt_floor_add_one ((x : ℚ) * t + 8 / 9)]

theorem next_ge (hx : 0 < x) (t : ℚ) : t ≤ next x t := by
  unfold next
  split
  · exact le_rfl
  exact (entry_later hx t).le

theorem next_le_advance (v : ι → ℕ) (i : ι) (t : ℚ) : next (v i) t ≤ advance v t :=
  le_sup' (fun j => next (v j) t) (mem_univ i)

theorem advance_ge (hp : ∀ i, 0 < v i) (t : ℚ) : t ≤ advance v t := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (next_ge (hp i) t).trans (next_le_advance v i t)

theorem advance_eq_good (hp : ∀ i, 0 < v i) (ht : 0 ≤ t) (h : advance v t = t) :
    Good v (t : ℝ) := by
  apply good_iff_fract.mpr
  intro i
  have he : (v i : ℚ) * t + 1 / 9 ≤ (count (v i) t : ℚ) := by
    by_contra hn
    have hnxt := next_le_advance v i t
    rw [h, next, ite_eq_right hn] at hnxt
    exact (entry_later (hp i) t).not_ge hnxt
  have hu : (count (v i) t : ℚ) ≤ (v i : ℚ) * t + 8 / 9 :=
    Nat.floor_le (by positivity)
  have hlo := (Rat.cast_le (K := ℝ)).mpr he
  have hhi := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hlo hhi
  have hf : ⌊(v i : ℝ) * t⌋ = (count (v i) t : ℤ) - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  unfold Int.fract
  rw [hf]
  push_cast
  constructor <;> linarith

/-- No later feasible real time can lie strictly before the jump. -/
theorem advance_le_good (hp : ∀ i, 0 < v i) (htu : (t : ℝ) ≤ u) (hu : Good v u) :
    (advance v t : ℝ) ≤ u := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset ι).Nonempty)
    (fun i => next (v i) t)
  unfold advance
  rw [hi, next]
  split
  · exact htu
  next hn =>
    have hx : (0 : ℝ) < v i := by exact_mod_cast hp i
    have ha := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge hn)
    push_cast at ha
    have hb := mul_le_mul_of_nonneg_left htu hx.le
    obtain ⟨hl,hr⟩ := good_iff_fract.mp hu i
    unfold Int.fract at hl hr
    have hm : (count (v i) t : ℤ) < ⌊(v i : ℝ) * u⌋ + 1 := by
      have hm' : (count (v i) t : ℝ) < (⌊(v i : ℝ) * u⌋ : ℝ) + 1 := by
        linarith
      exact_mod_cast hm'
    have hm' : (count (v i) t : ℝ) ≤ (⌊(v i : ℝ) * u⌋ : ℝ) := by
      exact_mod_cast (show (count (v i) t : ℤ) ≤ ⌊(v i : ℝ) * u⌋ by omega)
    push_cast
    apply (div_le_iff₀ hx).mpr
    linarith

/-- A strict jump crosses at least one entering endpoint. Each individual
count is monotone, including when two runners enter simultaneously. -/
theorem progress (hp : ∀ i, 0 < v i) (hne : advance v t ≠ t) :
    ∑ i, count (v i) t < ∑ i, count (v i) (advance v t) := by
  apply sum_lt_sum
  · intro i _
    exact Nat.floor_le_floor (add_le_add_left
      (mul_le_mul_of_nonneg_left (advance_ge hp t) (Nat.cast_nonneg _)) _)
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset ι).Nonempty)
    (fun i => next (v i) t)
  change advance v t = next (v i) t at heq
  rw [next] at heq
  split at heq
  · exact (hne heq).elim
  refine ⟨i,hi,?_⟩
  have hx : (0 : ℚ) < v i := by exact_mod_cast hp i
  have hm := (eq_div_iff hx.ne').mp heq
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith only [hm]

omit [Nonempty ι] in
theorem count_bound (v : ι → ℕ) (ht : t < 1) :
    ∑ i, count (v i) t ≤ ∑ i, v i := by
  apply sum_le_sum
  intro i _
  by_cases hn : 0 ≤ (v i : ℚ) * t + 8 / 9
  · apply Nat.le_of_lt_succ
    unfold count
    apply (Nat.floor_lt hn).mpr
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℚ) (v i))]
  rw [count,Nat.floor_of_nonpos (not_le.mp hn).le]
  exact Nat.zero_le _

theorem loop_ge (hp : ∀ i, 0 < v i) (n : ℕ) (t : ℚ) :
    t ≤ loop v n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    rw [loop]
    by_cases h : 1 ≤ t
    · simp [h]
    by_cases he : advance v t = t
    · simp [h, he]
    simpa [h, he] using (show t ≤ loop v n (advance v t) from
      (advance_ge hp t).trans (ih _))

theorem loop_le_good (hp : ∀ i, 0 < v i) (n : ℕ) (ht : (t : ℝ) ≤ u) (hu : Good v u) :
    (loop v n t : ℝ) ≤ u := by
  induction n generalizing t with
  | zero => exact ht
  | succ n ih =>
    rw [loop]
    by_cases h : 1 ≤ t
    · simpa [h] using ht
    by_cases he : advance v t = t
    · simpa [h, he] using ht
    simpa [h, he] using ih (advance_le_good hp ht hu)

/-- More remaining iterations than unvisited endpoints suffice to force
either clearance or an exit at or beyond time one. -/
theorem loop_done (hp : ∀ i, 0 < v i) (n : ℕ) (ht : 0 ≤ t)
    (budget : (∑ i, v i) < (∑ i, count (v i) t) + n) :
    1 ≤ loop v n t ∨ Good v (loop v n t : ℝ) := by
  induction n generalizing t with
  | zero =>
    left
    change 1 ≤ t
    by_contra! h
    exact (Nat.not_lt_of_ge (count_bound v h)) (by simpa using budget)
  | succ n ih =>
    rw [loop]
    by_cases h : 1 ≤ t
    · simp [h]
    by_cases he : advance v t = t
    · simp [h, he, advance_eq_good hp ht he]
    have hi := progress hp he
    have hb : (∑ i, v i) < (∑ i, count (v i) (advance v t)) + n := by omega
    simpa [h, he] using ih (ht.trans (advance_ge hp t)) hb

theorem solve_nonneg (hp : ∀ i, 0 < v i) : (0 : ℝ) ≤ solve v := by
  exact_mod_cast (show (0 : ℚ) ≤ solve v from loop_ge hp _ _)

theorem solve_le (hp : ∀ i, 0 < v i) (hu : 0 ≤ u) (hg : Good v u) :
    (solve v : ℝ) ≤ u :=
  loop_le_good hp _ (by simpa using hu) hg

theorem solve_good (hp : ∀ i, 0 < v i) (h : solve v < 1) : Good v (solve v : ℝ) := by
  exact (loop_done hp ((∑ i, v i)+1) (t:=0) le_rfl (by omega)).resolve_left h.not_ge

theorem solve_lt_one_iff (hp : ∀ i, 0 < v i) :
    solve v < 1 ↔ ∃ u : ℝ, 0 ≤ u ∧ Good v u := by
  refine ⟨fun h => ⟨_, solve_nonneg hp, solve_good hp h⟩, ?_⟩
  rintro ⟨s,_,hs⟩
  have h := solve_le hp (Int.fract_nonneg s) (good_fract.mpr hs)
  exact_mod_cast h.trans_lt (Int.fract_lt_one s)

theorem isLeast_of_exists (hp : ∀ i, 0 < v i) (h : ∃ s : ℝ, 0 ≤ s ∧ Good v s) :
    IsLeast {t : ℝ | 0 ≤ t ∧ Good v t} (solve v : ℝ) :=
  ⟨⟨solve_nonneg hp,solve_good hp ((solve_lt_one_iff hp).mpr h)⟩,fun _ hw =>
    solve_le hp hw.1 hw.2⟩

theorem solve_strict (hp : ∀ i, 0 < v i) (h : ∃ s : ℝ, 0 ≤ s ∧ Good v s) :
    0 < (solve v : ℝ) ∧ (solve v : ℝ) < 1 := by
  refine ⟨lt_of_le_of_ne (solve_nonneg hp) ?_, ?_⟩
  · intro hz
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := (isLeast_of_exists hp h).1.2 i
    rw [← hz] at hi
    norm_num at hi
  exact_mod_cast (solve_lt_one_iff hp).mpr h

/-- The value of the executable solver determines feasibility and gives the
least solution whenever one exists. -/
theorem specification (v : ι → ℕ) (hp : ∀ i, 0 < v i) :
    (solve v < 1 ↔ ∃ t : ℝ, 0 ≤ t ∧ Good v t) ∧
    (solve v < 1 → IsLeast {t : ℝ | 0 ≤ t ∧ Good v t} (solve v : ℝ)) :=
  ⟨solve_lt_one_iff hp,fun h => isLeast_of_exists hp ((solve_lt_one_iff hp).mp h)⟩

end Nine.FirstTime
