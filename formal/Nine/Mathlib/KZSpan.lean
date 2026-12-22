import Nine.Mathlib.KZSpec
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Initial segments of the real span of a rational triangular system.
These descriptions include the prescribed first row at every step. -/

namespace Nine.KZ
open Finset

variable {d n r : ℕ} {v : Fin n → ℤ} {u : Fin d → Fin n → ℚ}
variable {x y : Fin n → ℝ}

/-- Indices of earlier rows at stage r. -/
def below (d r : ℕ) : Finset (Fin d) := univ.filter (fun i => i.val < r)

@[simp] theorem mem_below {j : Fin d} : j ∈ below d r ↔ j.val < r := by simp [below]

theorem below_succ (hr : r < d) : below d (r+1) = insert ⟨r,hr⟩ (below d r) := by
  ext i
  simp only [mem_below, mem_insert, Fin.ext_iff]
  omega

def Span (v : Fin n → ℤ) (u : Fin d → Fin n → ℚ) (r : ℕ) (x : Fin n → ℝ) :=
  ∃ (a : ℝ) (b : Fin d → ℝ), ∀ i,
    x i = a * v i + ∑ j ∈ below d r, b j * (u j i : ℝ)

theorem Span.line (v : Fin n → ℤ) (u : Fin d → Fin n → ℚ) (r) (a : ℝ) :
    Span v u r (fun i => (v i : ℝ) * a) :=
  ⟨a, fun _ => 0, fun i => by simp [mul_comm]⟩

theorem Span.plus (hx : Span v u r x) (hy : Span v u r y) :
    Span v u r (fun i => x i + y i) := by
  obtain ⟨a,b,he⟩ := hx
  obtain ⟨c,e,hf⟩ := hy
  exact ⟨a+c,fun j => b j + e j,fun i => by
    simp only [he,hf,add_mul,sum_add_distrib]; ring⟩

theorem Span.times (hx : Span v u r x) (a : ℝ) :
    Span v u r (fun i => x i * a) := by
  obtain ⟨t,b,h⟩ := hx
  refine ⟨t*a,fun j => b j * a,fun i => ?_⟩
  dsimp only
  rw [h, add_mul, sum_mul]
  congr 1
  · ring
  apply sum_congr rfl
  intros
  ring

theorem Span.sum {ι : Type} (s : Finset ι) {f : ι → Fin n → ℝ}
    (h : ∀ j ∈ s, Span v u r (f j)) :
    Span v u r (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => 0,fun _ => by simp⟩
  | @insert j s hj ih =>
    simpa only [sum_insert hj] using (h j (mem_insert_self ..)).plus
      (ih fun q hq => h q (mem_insert_of_mem hq))

theorem Span.vector (v : Fin n → ℤ) (u : Fin d → Fin n → ℚ)
    (j : Fin d) (hj : j.val < r) : Span v u r (fun i => (u j i : ℝ)) := by
  refine ⟨0,fun l => if l = j then 1 else 0,fun i => ?_⟩
  simp [ite_mul,hj]

theorem Span.strip (hx : Span v u (r+1) x) (hr : r < d) :
    ∃ (a : ℝ) (f : Fin n → ℝ), Span v u r f ∧
      ∀ i, x i = f i + a * (u ⟨r,hr⟩ i : ℝ) := by
  obtain ⟨t,b,h⟩ := hx
  refine ⟨b ⟨r,hr⟩,fun i => t*v i + ∑ j ∈ below d r, b j * (u j i : ℝ),
    ⟨t,b,fun _ => rfl⟩,fun i => ?_⟩
  rw [h,below_succ hr,sum_insert (by simp)]
  ring

section
variable {v : Fin (d+1) → ℤ} {w : Fin d → Fin (d+1) → ℤ}
variable {u : Fin d → Fin (d+1) → ℚ} {l : Fin d → ℚ}

theorem Spec.triangular (hs : Spec v w u l) (j : Fin d) :
    ∃ f, Span v u j.val f ∧ ∀ i, (w j i : ℝ) = (u j i : ℝ) + f i := by
  obtain ⟨c,b,h⟩ := hs.tri j
  refine ⟨fun i => (c : ℝ)*v i + ∑ k ∈ below d j.val, (b k : ℝ) * (u k i : ℝ),
    ⟨c,fun k => b k,fun _ => rfl⟩,fun i => ?_⟩
  have he := congrArg (fun z : ℚ => (z : ℝ)) (h i)
  simpa only [Rat.cast_intCast, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, add_assoc,
    below, Fin.lt_def] using he

theorem Spec.row (hs : Spec v w u l) (j : Fin d) (hj : j.val < r) :
    Span v u r (fun i => (w j i : ℝ)) := by
  obtain ⟨c,b,h⟩ := hs.tri j
  have hr : Span v u r (fun i => ∑ k ∈ below d j.val, (u k i : ℝ) * (b k : ℝ)) :=
    Span.sum (f:=fun k i => (u k i : ℝ) * (b k : ℝ)) _ fun k hk =>
      (Span.vector v u k (lt_trans (mem_below.mp hk) hj)).times _
  have he (i) : (w j i : ℝ) = (u j i : ℝ) + (v i : ℝ)*c +
      ∑ k ∈ below d j.val, (u k i : ℝ)*(b k : ℝ) := by
    have hh := congrArg (fun z : ℚ => (z : ℝ)) (h i)
    simpa only [Rat.cast_intCast, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
      below, Fin.lt_def, mul_comm] using hh
  simp_rw [he]
  exact ((Span.vector v u j hj).plus (Span.line v u r c)).plus hr

theorem Spec.family (hs : Spec v w u l) (hr : r ≤ d) (a : ℝ) (b : Fin r → ℝ) :
    Span v u r (fun i => (v i : ℝ)*a + ∑ j, (w (Fin.castLE hr j) i : ℝ) * b j) :=
  (Span.line v u r a).plus (Span.sum (f:=fun j i => (w (Fin.castLE hr j) i : ℝ) * b j)
    _ fun j _ => (hs.row _ j.isLt).times _)

end
end Nine.KZ
