import Nine.Mathlib.KZDet

/-! A Korkine–Zolotarev reduction of the orthogonal projection of the
integer lattice, with a prescribed primitive first row. -/

open Finset
namespace Nine.KZ

variable {d : ℕ} {v : IV (d + 1)} {w : Fin (d + 1) → IV (d + 1)}
  {u : Fin (d + 1) → V (d + 1)} {P : Proj (d + 1)}

private theorem family_independent (C : Chain (d + 1) w u P) (hw : w 0 = v) :
    ∀ a : ℚ, ∀ b : Fin d → ℚ,
      (∀ i, a * (v i : ℚ) + ∑ j, b j * (w j.succ i : ℚ) = 0) → a = 0 ∧ ∀ j, b j = 0 := by
  intro a b h
  let c : Fin (d + 1) → ℚ := Fin.cons a b
  have hc : (∑ j, c j • rat (w j)) = 0 := by
    funext i
    rw [Fin.sum_univ_succ]
    simpa only [c, Fin.cons_zero, Fin.cons_succ, hw, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, rat, Pi.zero_apply] using h i
  have hz := Fintype.linearIndependent_iff.mp C.independent c hc
  refine ⟨by simpa only [c, Fin.cons_zero] using hz 0, fun j => ?_⟩
  simpa only [c, Fin.cons_succ] using hz j.succ

private theorem family_tri (C : Chain (d + 1) w u P) (hu : u 0 = rat v) (j : Fin d) :
    ∃ (c : ℚ) (b : Fin d → ℚ), ∀ i,
      (w j.succ i : ℚ) = u j.succ i + c * (v i : ℚ) +
        ∑ k ∈ univ.filter (fun k => k < j), b k * u k.succ i := by
  obtain ⟨c, hc⟩ := C.tri j.succ j.succ.isLt
  refine ⟨c 0, fun k => c k.succ, fun i => ?_⟩
  have h := congrFun hc i
  rw [Pi.add_apply, comb, Finset.sum_apply, before, sum_filter, Fin.sum_univ_succ] at h
  simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_lt_succ, ite_true,
    Nat.succ_lt_succ_iff, hu, rat, Pi.smul_apply, smul_eq_mul, sum_filter,
    Fin.lt_def, add_assoc] using h

/-- The orthogonalization starts at the prescribed vector. Only the remaining
directions are reduced. Consecutive projected squared lengths among them
satisfy the factor 3/4 estimate. -/
theorem exists_basis {d : ℕ} (v : Fin (d + 1) → ℤ) (hv : ∀ i, 0 < v i)
    (hp : ∀ c : ℤ, (∀ i, c ∣ v i) → c ∣ 1) :
    ∃ (w : Fin d → Fin (d + 1) → ℤ) (u : Fin d → Fin (d + 1) → ℚ) (l : Fin d → ℚ),
      Spec v w u l := by
  obtain ⟨w, u, P, C, hw, hu⟩ := full_chain v hv hp
  refine ⟨fun j => w j.succ, fun j => u j.succ, fun j => sq (u j.succ),
    family_independent C hw, fun j => sq_eq _, fun j => sq_pos (C.ne _ j.succ.isLt),
    ?_, ?_, ?_, ?_, family_tri C hu⟩
  · have h := C.product
    rw [Fin.prod_univ_succ, hu, sq_eq] at h
    exact h
  · intro j k he
    exact C.ratio j.succ k.succ (Nat.succ_pos _) k.succ.isLt (by simp [he])
  · intro j k hne
    exact C.orthogonal j.succ k.succ (fun h => hne (Fin.succ_injective _ h))
  · intro j
    have h := C.orthogonal j.succ 0 j.succ_ne_zero
    rw [hu] at h
    exact h

end Nine.KZ
