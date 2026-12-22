import Nine.Helpers.Family

/-! Restricting an independent family to any prefix. -/
namespace Nine
open Finset

variable {k d r : ℕ} {v : Fin k → ℤ} {w : Fin d → Fin k → ℤ}

def ExtendedIndependent (v : Fin k → ℤ) (w : Fin d → Fin k → ℤ) :=
  ∀ a : ℚ, ∀ b : Fin d → ℚ,
    (∀ i, a * (v i : ℚ) + ∑ j, b j * (w j i : ℚ) = 0) → a = 0 ∧ ∀ j, b j = 0

theorem ExtendedIndependent.prefix (hw : ExtendedIndependent v w) (hr : r ≤ d) :
    ExtendedIndependent v (fun j => w (Fin.castLE hr j)) := by
  intro a b h
  let c (j : Fin d) := if hj : j.val < r then b ⟨j,hj⟩ else 0
  have hc (j : Fin r) : c (Fin.castLE hr j) = b j := by
    simp [c]
  have he (i) : ∑ j, b j * (w (Fin.castLE hr j) i : ℚ) = ∑ j, c j * (w j i : ℚ) := by
    apply sum_of_injOn (Fin.castLE hr) (Fin.castLE_injective hr).injOn
    · exact fun _ _ => mem_univ _
    · intro j _ hne
      have hn : ¬ j.val < r := fun h' => hne ⟨⟨j.val,h'⟩,mem_univ _,Fin.ext rfl⟩
      simp [c,hn]
    · exact fun j _ => by rw [hc]
  have h' := hw a c fun i => by rw [← he]; exact h i
  exact ⟨h'.1, fun j => (hc j).symm.trans (h'.2 _)⟩

theorem ExtendedIndependent.no_multiple (hw : ExtendedIndependent v w) (j : Fin d)
    {s : ℤ} (he : ∀ i, w j i = s * v i) : False := by
  let b (q : Fin d) : ℚ := if q = j then 1 else 0
  have h := hw (-(s:ℚ)) b fun i => by simp [b, he, ite_mul]
  simpa [b] using h.2 j

end Nine
