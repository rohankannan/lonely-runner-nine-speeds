import Nine.Mathlib.KZSpec
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
All projections are rational. Their squared lengths on integer inputs have
a common denominator, so a least nonzero squared length exists by well
ordering. The projection trace counts the remaining dimensions.
-/

open Finset
namespace Nine.KZ

abbrev IV (n : ℕ) := Fin n → ℤ
abbrev V (n : ℕ) := Fin n → ℚ
abbrev Proj (n : ℕ) := V n →ₗ[ℚ] V n
variable {n : ℕ}

def rat (x : IV n) : V n := fun i => (x i : ℚ)

def unitVec (i : Fin n) : IV n := Pi.single i 1

def sq (x : V n) : ℚ := x ⬝ᵥ x

theorem sq_eq (x : V n) : sq x = ∑ i, (x i) ^ 2 := by
  simp only [sq, dotProduct, pow_two]

theorem sq_nonneg (x : V n) : 0 ≤ sq x := by
  rw [sq_eq]
  exact sum_nonneg fun i _ => _root_.sq_nonneg (x i)

theorem sq_zero {x : V n} : sq x = 0 ↔ x = 0 := dotProduct_self_eq_zero

theorem sq_pos {x : V n} (h : x ≠ 0) : 0 < sq x :=
  lt_of_le_of_ne (sq_nonneg x) fun e => h (sq_zero.mp e.symm)

theorem rat_unit (i : Fin n) : rat (unitVec i) = Pi.single i 1 := by
  funext j
  simp only [rat, unitVec, Pi.single_apply]
  split <;> simp

theorem rat_sub_mul (x z : IV n) (m : ℤ) :
    rat (x - m • z) = rat x - (m : ℚ) • rat z := by
  funext i
  simp only [rat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]

theorem unit_expansion (x : IV n) :
    rat x = ∑ i, (x i : ℚ) • rat (unitVec i) := by
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, rat, unitVec]

/-- Coefficient of a vector in a nonzero orthogonal direction. -/
def coeff (u x : V n) : ℚ := (x ⬝ᵥ u) / sq u

/-- Remove the component in the direction u from the current projection. -/
def cut (P : Proj n) (u : V n) : Proj n where
  toFun x := P x - coeff u x • u
  map_add' x y := by
    rw [map_add, coeff, add_dotProduct, add_div, add_smul, coeff, coeff]
    abel
  map_smul' a x := by
    simp only [map_smul, coeff, smul_dotProduct, smul_eq_mul, RingHom.id_apply,
      smul_sub, smul_smul, mul_div_assoc]

theorem cut_apply (P : Proj n) (u x : V n) : cut P u x = P x - coeff u x • u := rfl

/-- Orthogonal projection onto a subspace satisfies this identity. -/
def IsProj (P : Proj n) : Prop := ∀ x y, (P x ⬝ᵥ P y) = x ⬝ᵥ P y

theorem cut_orth {P : Proj n} (hp : IsProj P) {z : V n} (hu : P z ≠ 0) (x : V n) :
    cut P (P z) x ⬝ᵥ P z = 0 := by
  rw [cut_apply, sub_dotProduct, hp, smul_dotProduct, smul_eq_mul, coeff]
  change (x ⬝ᵥ P z) - ((x ⬝ᵥ P z) / sq (P z)) * sq (P z) = 0
  rw [div_mul_cancel₀ _ (sq_pos hu).ne', sub_self]

def tr (P : Proj n) : ℚ := ∑ i, P (rat (unitVec i)) i

theorem tr_id : tr (LinearMap.id : Proj n) = n := by
  simp [tr, rat_unit]

theorem tr_cut (P : Proj n) {u : V n} (hu : u ≠ 0) :
    tr (cut P u) = tr P - 1 := by
  have h (i : Fin n) : cut P u (rat (unitVec i)) i =
      P (rat (unitVec i)) i - (u i * u i) / sq u := by
    rw [cut_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff, rat_unit,
      single_dotProduct, one_mul, div_mul_eq_mul_div]
  unfold tr
  simp_rw [h]
  rw [sum_sub_distrib]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv]
  exact congrArg (_ - ·) (div_self (sq_pos hu).ne')

theorem tr_nonzero {P : Proj n} (ht : tr P ≠ 0) :
    ∃ x : IV n, P (rat x) ≠ 0 := by
  by_contra! h
  exact ht (sum_eq_zero fun i _ => congrFun (h _) i)

theorem tr_zero {P : Proj n} (hp : IsProj P) (ht : tr P = 0) (i : Fin n) :
    P (rat (unitVec i)) = 0 := by
  have h (j : Fin n) : sq (P (rat (unitVec j))) = P (rat (unitVec j)) j := by
    rw [sq, hp, rat_unit, single_dotProduct, one_mul]
  have hz : ∑ j, sq (P (rat (unitVec j))) = 0 := by simpa only [h, tr] using ht
  exact sq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz i (mem_univ i))

/-- Clearing the matrix entries once works simultaneously for every integer input. -/
private theorem denominator (P : Proj n) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : IV n, ∃ z : IV n, ∀ j,
      (z j : ℚ) = D * P (rat x) j := by
  let D := ∏ i, ∏ j, (P (rat (unitVec i)) j).den
  have hD : 0 < D := prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _
  have hdiv (i j : Fin n) : (P (rat (unitVec i)) j).den ∣ D :=
    dvd_trans (dvd_prod_of_mem (fun j => (P (rat (unitVec i)) j).den) (mem_univ j))
      (dvd_prod_of_mem (fun i => ∏ j, (P (rat (unitVec i)) j).den) (mem_univ i))
  have entry (i j : Fin n) : ∃ m : ℤ, (m : ℚ) = D * P (rat (unitVec i)) j := by
    obtain ⟨q, hq⟩ := hdiv i j
    let r := P (rat (unitVec i)) j
    refine ⟨(q : ℤ) * r.num, ?_⟩
    change ((↑q * r.num : ℤ) : ℚ) = D * r
    rw [hq, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm (r.den : ℚ),
      mul_assoc, Rat.den_mul_eq_num]
  choose c hc using entry
  refine ⟨D, hD, fun x => ⟨fun j => ∑ i, x i * c i j, fun j => ?_⟩⟩
  rw [unit_expansion x, map_sum, Finset.sum_apply, mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, hc]
  ring

private theorem discrete (P : Proj n) :
    ∃ B : ℚ, 0 < B ∧ ∀ x : IV n, ∃ m : ℕ, (m : ℚ) = B * sq (P (rat x)) := by
  obtain ⟨D, hD, h⟩ := denominator P
  refine ⟨(D : ℚ)^2, pow_pos (Nat.cast_pos.mpr hD) _, fun x => ?_⟩
  obtain ⟨z, hz⟩ := h x
  have hn : (0 : ℤ) ≤ ∑ j, (z j)^2 := sum_nonneg fun _ _ => _root_.sq_nonneg _
  refine ⟨(∑ j, (z j)^2).toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_sum, sq_eq, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_pow, hz, mul_pow]

def Shortest (P : Proj n) (z : IV n) : Prop :=
  P (rat z) ≠ 0 ∧ ∀ x : IV n, P (rat x) ≠ 0 → sq (P (rat z)) ≤ sq (P (rat x))

theorem exists_shortest (P : Proj n) (ht : tr P ≠ 0) : ∃ z, Shortest P z := by
  classical
  obtain ⟨B, hB, h⟩ := discrete P
  have start : ∃ m : ℕ, ∃ x : IV n, P (rat x) ≠ 0 ∧ (m : ℚ) = B * sq (P (rat x)) := by
    obtain ⟨x, hx⟩ := tr_nonzero ht
    obtain ⟨m, hm⟩ := h x
    exact ⟨m, x, hx, hm⟩
  obtain ⟨z, hz, hs⟩ := Nat.find_spec start
  refine ⟨z, hz, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := h x
  apply (mul_le_mul_iff_right₀ hB).mp
  rw [← hs, ← hm]
  exact Nat.cast_le.mpr (Nat.find_min' start ⟨x, hx, hm⟩)

end Nine.KZ
