import Nine.Mathlib.KZChain
import Mathlib.LinearAlgebra.Matrix.Block
/-!
The integer kernel invariant gives a left inverse over the integers at full
length. Triangular orthogonalization preserves the determinant. Taking the
Gram determinant then gives the product of the squared lengths.
-/

open Finset
namespace Nine.KZ
variable {n : ℕ} {w : Fin n → IV n} {u : Fin n → V n} {P : Proj n}

theorem Chain.orthogonal (C : Chain n w u P) (i j : Fin n) (hij : i ≠ j) :
    u i ⬝ᵥ u j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [dotProduct_comm]
    exact C.orth _ _ j.isLt h
  · exact C.orth _ _ i.isLt h

theorem Chain.left_inverse (C : Chain n w u P) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, X * Matrix.of w = 1 := by
  have ht : tr P = 0 := by linarith only [C.trace_eq]
  have rows (i : Fin n) : ∃ c : Fin n → ℤ, unitVec i = comb n c w :=
    C.integral _ (tr_zero C.isProj ht i)
  choose c hc using rows
  refine ⟨Matrix.of c, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : before n n = univ := by
    ext k
    simp [mem_before]
  simpa only [Matrix.of_apply, comb, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    unitVec, Pi.single_apply, eq_comm] using (congrFun (hc i) j).symm

theorem Chain.unit_det (C : Chain n w u P) : (Matrix.of w).det ^ 2 = 1 := by
  obtain ⟨X, hX⟩ := C.left_inverse
  have hd := congrArg Matrix.det hX
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hu : (Matrix.of w).det ∣ 1 := ⟨X.det, by rw [mul_comm, hd]⟩
  have h1 : (Matrix.of w).det.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hu)
  rw [← Int.natAbs_sq, h1]
  norm_num

theorem Chain.independent (C : Chain n w u P) :
    LinearIndependent ℚ (fun j => rat (w j)) := by
  obtain ⟨X, hX⟩ := C.left_inverse
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := (Matrix.of w).map fun x => (x : ℚ))
  rw [← Int.cast_det]
  exact Int.cast_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse hX)

theorem Chain.det_eq (C : Chain n w u P) :
    ((Matrix.of w).det : ℚ) = (Matrix.of u).det := by
  have rows (i : Fin n) : ∃ c : Fin n → ℚ, rat (w i) = u i + comb i.val c u :=
    C.tri i i.isLt
  choose c hc using rows
  let L := Matrix.of fun i j => if j < i then c i j else 0
  have hL : (1 + L).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [L, h.ne, h.not_gt]
  have hd : (1 + L).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hL]
    simp [L]
  have hw : ((Matrix.of w).map fun x => (x : ℚ)) = (1 + L) * Matrix.of u := by
    rw [add_mul, one_mul]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    have h := congrFun (hc i) j
    rw [Pi.add_apply, comb, Finset.sum_apply] at h
    simpa only [Matrix.map_apply, Matrix.of_apply, L, rat, before, Pi.smul_apply,
      smul_eq_mul, sum_filter, ite_mul, zero_mul, Fin.lt_def] using h
  rw [Int.cast_det, hw, Matrix.det_mul, hd, one_mul]

theorem Chain.product (C : Chain n w u P) : (∏ j, sq (u j)) = 1 := by
  have gram : Matrix.of u * (Matrix.of u).transpose = Matrix.diagonal (fun j => sq (u j)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right h]
      exact C.orthogonal i j h
  have hg := congrArg Matrix.det gram
  rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two, Matrix.det_diagonal] at hg
  rw [← hg, ← C.det_eq, ← Int.cast_pow, C.unit_det, Int.cast_one]

end Nine.KZ
