import Nine.Search.Lift
import Mathlib.Algebra.BigOperators.Fin

/-! Only natural-number gcds are involved in the executable shift test. -/

namespace Nine.Search

variable {k m p d : ℕ} {x : Fin k → ℕ} {row : List ℕ}

theorem folded_gcd_sub {u : ℕ} (hm : 0 < m) (hd : d ∣ m) (hu : Nat.Coprime u m)
    (a : ℕ) : d.gcd (folded m (a * u)) = d.gcd a := by
  have reduce (z : ℕ) : d.gcd z = d.gcd (z.gcd m) := by
    rw [Nat.gcd_comm z, ← Nat.gcd_assoc, Nat.gcd_eq_left hd]
  rw [reduce, fold_gcd hm, hu.gcd_mul_right_cancel, ← reduce]

theorem loss_eq (k d a : ℕ) : loss k d a = shiftCost (numer k) (denom k) d a := by
  simp only [loss, beq_iff_eq, Nat.gcd_eq_left_iff_dvd, shiftCost,
    Int.natCast_dvd_natCast, Int.natAbs_natCast]

theorem shiftCheck_sound (hm : 0 < m) (hd : 1 < d) (hdm : d ∣ m)
    (h : shiftCheck k d row = true) : Rejects k m row := by
  rintro x ⟨u,hu,hp⟩
  have hh := (hp.map (loss k d)).sum_eq
  rw [List.map_ofFn, List.sum_ofFn] at hh
  have he (i : Fin k) : (loss k d ∘ foldedRow x m u) i =
      shiftCost (numer k) (denom k) d (x i) := by
    rw [← loss_eq]
    simp only [Function.comp_apply, foldedRow, loss, folded_gcd_sub hm hdm hu]
  rw [shiftCheck, Nat.blt_eq] at h
  rw [hh] at h
  simp only [he] at h
  exact ⟨d, hdm, by omega, Or.inr (Or.inl ⟨hd,h⟩)⟩

theorem Represents.odd (hm : 0 < m) (h₂ : 2 ∣ m) (ho : ∃ i, ¬ 2 ∣ x i)
    (h : Represents x m row) : ∃ a ∈ row, ¬ 2 ∣ a := by
  obtain ⟨u,hu,hp⟩ := h
  obtain ⟨i,hi⟩ := ho
  refine ⟨_,hp.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),?_⟩
  unfold foldedRow
  rw [← Nat.gcd_eq_left_iff_dvd, folded_gcd_sub hm h₂ hu, Nat.gcd_eq_left_iff_dvd]
  exact hi

theorem Represents.perm {r : List ℕ} (h : Represents x m row) (hp : row.Perm r) :
    Represents x m r := by
  obtain ⟨u,hu,hr⟩ := h
  exact ⟨u,hu,hp.symm.trans hr⟩

theorem Safe.perm {r : List ℕ} (h : Safe k p m row) (hp : row.Perm r) :
    Safe k p m r := fun _ hi hr => h _ hi (hr.perm hp.symm)

end Nine.Search
