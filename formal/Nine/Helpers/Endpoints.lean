import Nine.Definitions.Statement
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
An exact, finite test for each fixed tuple, without a bound on its entries.
We include the endpoints. Sampling only interiors can miss equality.
-/

namespace Nine

variable {ι : Type} {v : ι → ℕ} {t : ℝ}

/-- The shorter distance on the unit circle in terms of a fractional part. -/
theorem good_iff_fract : Good v t ↔
    ∀ i, (1 : ℝ) / 9 ≤ Int.fract (v i * t) ∧ Int.fract (v i * t) ≤ 8 / 9 := by
  unfold Good
  apply forall_congr'
  intro i
  rw [dist_zero_right, UnitAddCircle.norm_eq, abs_sub_round_eq_min, le_min_iff]
  constructor <;> rintro ⟨l, r⟩ <;> exact ⟨l, by linarith⟩

theorem good_fract : Good v (Int.fract t) ↔ Good v t := by
  have h (i : ι) : Int.fract ((v i : ℝ) * Int.fract t) = Int.fract ((v i : ℝ) * t) := by
    change Int.fract ((v i : ℝ) * (t - ↑⌊t⌋)) = _
    rw [mul_sub]
    simpa only [Int.cast_mul, Int.cast_natCast] using
      Int.fract_sub_intCast ((v i : ℝ) * t) ((v i : ℤ) * ⌊t⌋)
  simp only [good_iff_fract, h]

/-- For any fixed lap numbers, the acceptable times form an intersection of
closed intervals. Its largest lower endpoint still belongs to all the intervals. -/
theorem good_left_endpoint [Finite ι] [Nonempty ι]
    (hp : ∀ i, 0 < v i) (ht : Good v t) :
    ∃ i, ∃ k : ℕ, k < v i ∧ Good v (((9*k+1 : ℕ) : ℝ) / ↑(9 * v i : ℕ)) := by
  let u := Int.fract t
  let z (i : ι) := ⌊(v i : ℝ) * u⌋
  let L (i : ι) := ((z i : ℝ) + 1 / 9) / v i
  have pos (i : ι) : (0 : ℝ) < v i := by exact_mod_cast hp i
  have hu : Good v u := good_fract.mpr ht
  have bounds (i : ι) : (1 : ℝ) / 9 ≤ v i * u - z i ∧ v i * u - z i ≤ 8 / 9 :=
    good_iff_fract.mp hu i
  have below (i : ι) : L i ≤ u := by
    have := (bounds i).1
    exact (div_le_iff₀ (pos i)).mpr (by linarith)
  obtain ⟨i, hi⟩ := Finite.exists_max L
  have hz : 0 ≤ z i := Int.floor_nonneg.mpr (mul_nonneg (pos i).le (Int.fract_nonneg t))
  have hz' : z i < (v i : ℤ) := by
    apply Int.floor_lt.mpr
    rw [Int.cast_natCast]
    exact mul_lt_of_lt_one_right (pos i) (Int.fract_lt_one t)
  have hcast : ((z i).toNat : ℝ) = z i := by exact_mod_cast Int.toNat_of_nonneg hz
  refine ⟨i, (z i).toNat, by omega, ?_⟩
  have heq : ((9*(z i).toNat+1 : ℕ) : ℝ) / ↑(9 * v i : ℕ) = L i := by
    push_cast
    rw [hcast]
    unfold L
    have := pos i
    field_simp
  rw [heq, good_iff_fract]
  intro j
  have a := (div_le_iff₀ (pos j)).mp (hi j)
  have b := mul_le_mul_of_nonneg_left (below i) (pos j).le
  have c := (bounds j).2
  have he : ⌊(v j : ℝ) * L i⌋ = z j :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold Int.fract
  rw [he]
  constructor <;> linarith

/-- Integer test for the time a/q. -/
def Grid (v : ι → ℕ) (a q : ℕ) : Prop :=
  ∀ j, q ≤ min ((v j * a) % q) (q - (v j * a) % q) * 9

theorem good_div_iff {a q : ℕ} (hq : 0 < q) :
    Good v ((a : ℝ) / q) ↔ Grid v a q := by
  unfold Good Grid
  apply forall_congr'
  intro j
  rw [dist_zero_right, UnitAddCircle.norm_eq, ← mul_div_assoc, ← Nat.cast_mul,
      abs_sub_round_div_natCast_eq, div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
  norm_cast

/-- Existence of an arbitrary nonnegative real time is equivalent to checking
at most the sum of the speeds many explicit fractions. -/
theorem exists_iff_endpoint [Finite ι] [Nonempty ι] (hp : ∀ i, 0 < v i) :
    (∃ t : ℝ, 0 ≤ t ∧ Good v t) ↔
      ∃ i, ∃ k : ℕ, k < v i ∧ Grid v (9 * k + 1) (9 * v i) := by
  constructor
  · rintro ⟨t, _, ht⟩
    obtain ⟨i, k, hk, h⟩ := good_left_endpoint hp ht
    exact ⟨i, k, hk, (good_div_iff (Nat.mul_pos (by decide) (hp i))).mp h⟩
  · rintro ⟨i, k, _, h⟩
    exact ⟨_, by positivity, (good_div_iff (Nat.mul_pos (by decide) (hp i))).mpr h⟩

end Nine
