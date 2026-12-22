import Nine.Compute.Score
import Nine.Search.Orbit

/-! The least folded quotient admits a row minimizing the score, and all
permutations of that row survive the duplicate check. -/

namespace Nine.Search

variable {k p b : ℕ} {x : Fin k → ℕ} {r r' : List ℕ}

theorem score_perm (h : r.Perm r') : score r = score r' := by
  induction h with
  | nil => rfl
  | cons y _ ih => rw [score, score, ih]
  | swap a b r =>
    simp only [score]
    exact Nat.add_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem scoreFold_eq (p a : ℕ) : scoreFold p a = folded p a := by
  change (if Nat.ble (a%p + a%p) p then a%p else p - a%p) = min (a%p) (p - a%p)
  simp only [Nat.ble_eq]
  split <;> omega

theorem scaledScore_eq (p u : ℕ) (r : List ℕ) :
    scaledScore p u r = score (rescale p u r) := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    rw [scaledScore, ih, scoreFold_eq]
    rfl

theorem rowBits_spec (r : List ℕ) (y : ℕ) : (rowBits r).testBit y = true ↔ y ∈ r := by
  induction r with
  | nil => simp [rowBits]
  | cons a r ih =>
    change ((1 <<< a) ||| rowBits r).testBit y = true ↔ y ∈ a::r
    simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem skipAt_improves {y : ℕ}
    (ht : skipAt p b (rowBits r) (score r) r y = true) :
    folded p (b*y) ∈ r ∧ score (rescale p (reciprocal p y) r) < score r := by
  match y with
  | 0 | 1 => simp [skipAt] at ht
  | y+2 =>
    simp only [skipAt, Bool.and_eq_true, Nat.blt_eq, scoreFold_eq, scaledScore_eq] at ht
    refine ⟨(rowBits_spec _ _).mp ?_, ht.2⟩
    change (1 &&& (rowBits r >>> folded p (b*(y+2))) != 0) = true
    exact bne_iff_ne.mpr (Nat.ne_of_gt ht.1)

/-- The inexpensive membership test in the input row supplies membership
of b after rescaling. The preverified unit table supplies the inverse. -/
theorem skip_improves (hp : 0 < p) (hb : b < width p) (hu : unitsOK p = true)
    (hi : Input p x) (hr : Represents x p r) (hs : skip p b r = true) :
    ∃ l, Represents x p l ∧ 1 ∈ l ∧ b ∈ l ∧ score l < score r := by
  obtain ⟨y,hy,ht⟩ := List.any_eq_true.mp hs
  obtain ⟨hm,hs'⟩ := skipAt_improves ht
  obtain ⟨hc,he⟩ := unit_at hu (hr.range hp hi y hy)
  refine ⟨_,hr.rescale hp hc,List.mem_map.mpr ⟨y,hy,he⟩,
    List.mem_map.mpr ⟨_,hm,?_⟩,hs'⟩
  rw [folded_mul _ _ _ hp, Nat.mul_assoc, Nat.mul_comm b,
    ← folded_mul _ _ b hp, he, one_mul]
  unfold width at hb
  unfold folded
  rw [Nat.mod_eq_of_lt (by omega : b < p), min_eq_left (by omega)]

theorem position_best (hp : 0 < p) (hk : 0 < k)
    (hu : unitsOK p = true) (hgrid : pass (numer k * p) (denom k) p (p/2) 1 = true)
    (hi : Input p x) (hf : ¬ Killed x (top p)) :
    ∃ b r, 1 < b ∧ b < width p ∧ Represents x p (b::1::r) ∧ Compatible p b (b::1::r) ∧
      ∀ r' : List ℕ, (b::1::r).Perm r' → skip p b r' = false := by
  classical
  let hex := position_exists hp hk hu hgrid hi hf
  let b := Nat.find hex
  obtain ⟨hb,l₀,hl₀,h1₀,hm₀⟩ := Nat.find_spec hex
  have hex' : ∃ n : ℕ, ∃ l : List ℕ,
      Represents x p l ∧ 1 ∈ l ∧ b ∈ l ∧ score l = n :=
    ⟨_,l₀,hl₀,h1₀,hm₀,rfl⟩
  obtain ⟨l,hl,h1,hmem,hscore⟩ := Nat.find_spec hex'
  have hwidth := (hl.range hp hi b hmem).2
  have hmin (y : ℕ) (hy : y ∈ l) (z : ℕ) (hz : z ∈ l) : ratioOK p b y z = true := by
    obtain ⟨hc,he⟩ := unit_at hu (hl.range hp hi y hy)
    let q := folded p (z * reciprocal p y)
    rw [ratioOK, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
    rcases le_or_gt q 1 with hq|hq
    · exact Or.inl hq
    right
    apply Nat.find_min' hex
    exact ⟨hq,_,hl.rescale hp hc,List.mem_map.mpr ⟨y,hy,he⟩,
      List.mem_map.mpr ⟨z,hz,rfl⟩⟩
  have hperm := (List.perm_cons_erase hmem).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hb.ne).mpr h1)).cons _)
  refine ⟨b,_,hb,hwidth,hl.perm hperm,?_,?_⟩
  · intro y hy z hz
    have hyl := hperm.mem_iff.mpr hy
    have hzl := hperm.mem_iff.mpr hz
    rw [compatible, Bool.and_eq_true]
    exact ⟨hmin _ hyl _ hzl,hmin _ hzl _ hyl⟩
  · intro r' hr'
    have hperm' := hperm.trans hr'
    apply Bool.eq_false_iff.mpr
    intro hs
    obtain ⟨l',hl',h1',hb',hlt⟩ := skip_improves hp hwidth hu hi (hl.perm hperm') hs
    have hbest : Nat.find hex' ≤ score l' := Nat.find_min' hex' ⟨l',hl',h1',hb',rfl⟩
    rw [← score_perm hperm', hscore] at hlt
    exact (not_lt_of_ge hbest) hlt

end Nine.Search
