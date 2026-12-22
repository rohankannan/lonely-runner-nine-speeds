import Nine.Proof.Reduction
import Mathlib.Data.Fintype.EquivFin

/-! Two consequences of the precise metric formulation. One gives a
rational witness, and the other dispenses with a choice of labels. -/
namespace Nine

theorem Target.endpoint (h : Target) (v : Fin 9 → ℕ) (hv : Admissible v) :
    ∃ i, ∃ k : ℕ, k < v i ∧ Good v (((9*k+1 : ℕ) : ℝ) / ↑(9 * v i : ℕ)) := by
  obtain ⟨t,_,ht⟩ := h v hv
  exact good_left_endpoint hv.1 ht

theorem Target.strict_time (h : Target) (v : Fin 9 → ℕ) (hv : Admissible v) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Good v t := by
  obtain ⟨i,k,hk,ht⟩ := h.endpoint v hv
  have hq : 0 < ((9 * v i : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) (hv.1 i)
  refine ⟨_,div_pos (by positivity) hq,?_,ht⟩
  apply (div_lt_one hq).mpr
  exact_mod_cast (by omega : 9*k+1 < 9*v i)

theorem Target.for_set (h : Target) (s : Finset ℕ) (hc : s.card = 9)
    (hp : ∀ a ∈ s, 0 < a) (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+b ∉ s) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ a ∈ s,
      (1 : ℝ) / 9 ≤ dist ((((a : ℝ) * t) : UnitAddCircle)) 0 := by
  let e := (Finset.equivFinOfCardEq hc).symm
  let v : Fin 9 → ℕ := fun i => (e i).val
  have hi : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have hv : Admissible v := by
    refine ⟨fun i => hp _ (e i).property,hi,?_⟩
    intro i j k hij _ _ hsum
    have hn := hs (v i) (e i).property (v j) (e j).property (hi.ne hij)
    rw [hsum] at hn
    exact hn (e k).property
  obtain ⟨t,ht,hu,hg⟩ := h.strict_time v hv
  refine ⟨t,ht,hu,?_⟩
  intro a ha
  obtain ⟨i,he⟩ := e.surjective ⟨a,ha⟩
  have hx : v i = a := congrArg Subtype.val he
  simpa only [hx] using hg i

end Nine
