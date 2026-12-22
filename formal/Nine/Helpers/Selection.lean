import Nine.Data.Moduli
import Nine.Helpers.Thin
import Nine.Helpers.Basic

namespace Nine

/-- Pigeonholing gives a height bound first. The explicit prime list then
gives a single modulus avoiding all coordinates at once. -/
theorem select_modulus {k : ℕ} {v : Fin k → ℤ}
    (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (hv : Eligible v) (hg : Primitive v)
    (hp : PlaneBound v (planeGoal k)) (hf : ¬ Wins v (goal k)) :
    ∃ p ∈ moduli k, ∀ i, ¬ (p : ℤ) ∣ v i := by
  obtain ⟨hR,hc,hsize,_⟩ := valid_moduli h₁ h₂
  let f (i : Fin k) := (v i).natAbs
  have bound (i : Fin k) : f i ≤ scale k ^ (k - 1) :=
    speed_bound hR hv.sep hg hp hf i
  have hprod : (∏ i, f i) < (moduli k).prod := by
    apply lt_of_le_of_lt _ hsize
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_pow_card Finset.univ f _ (fun i _ => bound i)
  have hpos : 0 < ∏ i, f i :=
    Finset.prod_pos fun i _ => Int.natAbs_pos.mpr (hv.sep.1 i)
  by_contra! hall
  have hdiv : (moduli k).prod ∣ (∏ i, f i) := by
    apply coprimeCheck.dvd hc
    intro p h
    obtain ⟨i,hi⟩ := hall p h
    have hvp : p ∣ f i := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hi
    exact hvp.trans (Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  exact (Nat.not_le_of_gt hprod) (Nat.le_of_dvd hpos hdiv)

end Nine
