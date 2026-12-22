import Nine.Mathlib.KZProjection

/-!
Rounding in a shortest projected direction has two consequences.
It gives an integral lift for the enlarged kernel and bounds the drop
in squared length at the next step. For the prescribed first row the
integral lift follows from primitivity.
-/

open Finset
namespace Nine.KZ

variable {n m : ℕ} {P : Proj n} {z : IV n}

/-- The kernel after removing z acquires one integral generator.
Only positive indices have to enforce the adjacent length estimate. -/
structure Choice (m : ℕ) (P : Proj n) (z : IV n) : Prop where
  ne : P (rat z) ≠ 0
  lift : ∀ x : IV n, cut P (P (rat z)) (rat x) = 0 →
    ∃ b : ℤ, P (rat (x - b • z)) = 0
  lower : 0 < m → ∀ x : IV n, cut P (P (rat z)) (rat x) ≠ 0 →
    3 * sq (P (rat z)) ≤ 4 * sq (cut P (P (rat z)) (rat x))

private theorem pythagoras {x y : V n} (h : x ⬝ᵥ y = 0) (a : ℚ) :
    sq (x + a • y) = sq x + a^2 * sq y := by
  have hy : y ⬝ᵥ x = 0 := (dotProduct_comm y x).trans h
  simp only [sq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h, hy]
  ring

private theorem rounded (hp : IsProj P) (hz : P (rat z) ≠ 0) (x : IV n) :
    ∃ b : ℤ,
      sq (cut P (P (rat z)) (rat x)) ≤ sq (P (rat (x - b • z))) ∧
      sq (P (rat (x - b • z))) ≤ sq (cut P (P (rat z)) (rat x)) + sq (P (rat z)) / 4 := by
  let u := P (rat z)
  let a := coeff u (rat x)
  let b := round a
  have hb : (a - b)^2 ≤ (1 : ℚ) / 4 := by
    calc
      _ = |a - b|^2 := (sq_abs _).symm
      _ ≤ ((1 : ℚ) / 2)^2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round a) _
      _ = _ := by norm_num
  have id : P (rat (x - b • z)) = cut P u (rat x) + (a - b) • u := by
    rw [rat_sub_mul, map_sub, map_smul, cut_apply, sub_smul]
    dsimp only [a, u]
    abel
  refine ⟨b, ?_⟩
  rw [id, pythagoras (cut_orth hp hz _)]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (_root_.sq_nonneg _) (sq_nonneg _)),
    add_le_add_right (by
      have h := mul_le_mul_of_nonneg_right hb (sq_nonneg u)
      linarith only [h]) _⟩

theorem shortest_choice (hp : IsProj P) (hz : Shortest P z) : Choice m P z := by
  refine ⟨hz.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, _, hb⟩ := rounded hp hz.1 x
    refine ⟨b, ?_⟩
    by_contra hn
    rw [sq_zero.mpr hx] at hb
    linarith only [hb, sq_pos hz.1, hz.2 _ hn]
  · intro _ x hx
    obtain ⟨b, hlo, hhi⟩ := rounded hp hz.1 x
    have hn : P (rat (x - b • z)) ≠ 0 :=
      fun he => (sq_pos hx).not_ge (hlo.trans_eq (sq_zero.mpr he))
    linarith only [hhi, hz.2 _ hn]

/-- A rational multiple of a positive primitive integral vector can be
integral only when its scalar is integral. -/
private theorem primitive_line (v : IV n) (hv : ∀ i, 0 < v i)
    (hp : ∀ c : ℤ, (∀ i, c ∣ v i) → c ∣ 1) (x : IV n)
    (a : ℚ) (h : rat x = a • rat v) : (a.num : ℚ) = a := by
  have hx (i : Fin n) : (x i : ℚ) = a * (v i : ℚ) := congrFun h i
  have hden (i : Fin n) : (a.den : ℤ) ∣ v i := by
    have he : a = Rat.divInt (x i) (v i) := by
      rw [Rat.divInt_eq_div]
      exact (eq_div_iff (Int.cast_ne_zero.mpr (hv i).ne')).mpr (hx i).symm
    rw [he]
    exact Rat.den_dvd _ _
  have h1 : a.den ∣ 1 := Int.ofNat_dvd.mp (by simpa using hp _ hden)
  exact (Rat.den_eq_one_iff a).mp (Nat.eq_one_of_dvd_one h1)

theorem initial_choice {d : ℕ} (v : IV (d + 1)) (hv : ∀ i, 0 < v i)
    (hp : ∀ c : ℤ, (∀ i, c ∣ v i) → c ∣ 1) :
    Choice 0 (LinearMap.id : Proj (d + 1)) v := by
  refine ⟨?_, ?_, by omega⟩
  · intro he
    exact (Int.cast_ne_zero.mpr (hv 0).ne' : (v 0 : ℚ) ≠ 0) (congrFun he 0)
  · intro x hx
    let a := coeff (rat v) (rat x)
    have he : rat x = a • rat v := sub_eq_zero.mp hx
    have ha := primitive_line v hv hp x a he
    refine ⟨a.num, ?_⟩
    rw [LinearMap.id_apply, rat_sub_mul, ha, ← he, sub_self]

end Nine.KZ
