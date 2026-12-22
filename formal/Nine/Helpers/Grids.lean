import Nine.Definitions.Sieve
import Nine.Helpers.Basic

namespace Nine

variable {k : ℕ} {x : Fin k → ℕ} {v : Fin k → ℤ} {m s : ℕ}

theorem denom_pos (k : ℕ) : 0 < denom k := by
  unfold denom
  split_ifs <;> omega

theorem numer_pos (k : ℕ) : 0 < numer k := by
  unfold numer
  split_ifs <;> omega

theorem Clears.wins (hm : 0 < m) (hc : Clears x m s) :
    Wins (fun i => (x i : ℤ)) (goal k) := by
  have hb := denom_pos k
  refine ⟨s / (m : ℝ), fun i => ?_⟩
  rw [Int.cast_natCast, UnitAddCircle.norm_eq, ← mul_div_assoc, ← Nat.cast_mul,
    abs_sub_round_div_natCast_eq, goal, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc i

theorem Excluded.not_eligible (he : Excluded x) :
    ¬ Eligible (fun i => (x i : ℤ)) := by
  intro hv
  rcases he with ⟨i,hi⟩ | ⟨i,j,hij,he⟩ | ⟨hk,i,j,l,hij,hil,hjl,he⟩ | ⟨hk,j,hj,ha,hb⟩
  · have := hv.pos i
    omega
  · exact hij (hv.inj (congrArg Nat.cast he))
  · apply hv.nine hk i j l hij hil hjl 1 1 (-1) (by decide) (by decide) (by decide)
    simp only [one_mul, neg_mul]
    omega
  · apply hv.eight hk
    refine ⟨x j, by omega, ?_, ?_⟩
    · intro i
      obtain ⟨r,hr⟩ := ha i
      refine ⟨r.val + 1, by omega, by omega, ?_⟩
      rw [abs_of_nonneg (by omega : (0:ℤ) ≤ ↑(x i))]
      exact_mod_cast hr
    · intro a h₁ h₂
      let r : Fin 8 := ⟨(a-1).toNat, by omega⟩
      obtain ⟨i,hi⟩ := hb r
      refine ⟨i, ?_⟩
      rw [abs_of_nonneg (by omega : (0:ℤ) ≤ ↑(x i)), hi, Nat.cast_mul]
      congr 1
      dsimp [r]
      omega

theorem Settled.wins (h : Settled x m) (he : Eligible (fun i => (x i : ℤ))) :
    Wins (fun i => (x i : ℤ)) (goal k) := by
  rcases h with h | ⟨_,_,hq,_,_,hc⟩
  · exact (h.not_eligible he).elim
  · exact hc.wins hq

theorem abs_toNat (hp : ∀ i, 0 < v i) : (fun i => ((v i).toNat : ℤ)) = v :=
  funext fun i => Int.toNat_of_nonneg (hp i).le

/-- A signed residue of smallest possible magnitude. -/
def center (m n : ℕ) : ℤ :=
  if n % m ≤ m - n % m then (n % m : ℕ) else ((n % m : ℕ) : ℤ) - m

theorem center_abs (m n : ℕ) (hm : 0 < m) : |center m n| = (folded m n : ℤ) := by
  have := Nat.mod_lt n hm
  unfold center folded
  split
  · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ ↑(n % m))]
    omega
  · rw [abs_of_nonpos (by omega : ((n % m : ℕ) : ℤ) - m ≤ 0)]
    omega

theorem center_mod (m n : ℕ) : center m n ≡ n [ZMOD (m : ℤ)] := by
  have h : ((n % m : ℕ) : ℤ) ≡ n [ZMOD (m : ℤ)] := by
    apply Int.natCast_modEq_iff.mpr
    exact Nat.mod_mod _ _
  unfold center
  split
  · exact h
  · apply Int.ModEq.trans _ h
    rw [Int.modEq_iff_dvd, sub_sub_cancel]

end Nine
