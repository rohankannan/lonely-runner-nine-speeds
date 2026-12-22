import Nine.Search.Rows

/-! A short modular vector can close a branch using a finite integer test. -/

namespace Nine.Search

private theorem folded_opposite (m a b : ℕ) (hm : 0 < m) (hab : m ∣ a + b) :
    folded m a = folded m b := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  have hz : (a % m + b % m) % m = 0 := by
    rw [← Nat.add_mod, Nat.mod_eq_zero_of_dvd hab]
  unfold folded
  by_cases h : a % m + b % m < m
  · rw [Nat.mod_eq_of_lt h] at hz
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)] at hz
    omega

/-- Folding the first operand does not change a folded product. -/
theorem folded_mul (m a s : ℕ) (hm : 0 < m) :
    folded m (folded m a * s) = folded m (a * s) := by
  trans folded m (a % m * s)
  · change folded m (min (a % m) (m - a % m) * s) = _
    rcases le_total (a % m) (m - a % m) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      apply folded_opposite m _ _ hm
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.mod_lt a hm).le]
      exact Nat.dvd_mul_right _ _
  · simp only [folded, Nat.mod_mul_mod]

/-- The order of the input row only affects the order of testing. -/
theorem shortAt_perm {k m s : ℕ} {row row' : List ℕ} (p : row.Perm row') :
    shortAt k m s row = shortAt k m s row' := by
  have q := p.map (fun x => folded m (x * s))
  apply Bool.eq_iff_iff.mpr
  simp only [shortAt, shortExcluded, shortTriple, shortEight, shortTime,
    Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, decide_eq_true_iff, p.mem_iff, q.mem_iff, q.nodup_iff]

private theorem shortExcluded_iff {k : ℕ} {z : List ℕ} {y : Fin k → ℕ}
    (p : z.Perm (List.ofFn y)) : shortExcluded k z = true ↔ Excluded y := by
  have mem (a : ℕ) : a ∈ z ↔ ∃ i, y i = a := p.mem_iff.trans List.mem_ofFn
  have entry (i : Fin k) : y i ∈ z := (mem _).mpr ⟨i, rfl⟩
  have nodup : z.Nodup ↔ Function.Injective y := p.nodup_iff.trans List.nodup_ofFn
  simp only [shortExcluded, shortTriple, shortEight, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_iff, List.any_eq_true, List.all_eq_true,
    List.contains_iff_mem, List.mem_range]
  rw [nodup]
  constructor
  · rintro (hz | hd | ⟨hk, a, ha, pos, b, hb, lt, hs⟩ | ⟨hk, a, ha, pos, cover, sub⟩)
    · exact Or.inl ((mem 0).mp hz)
    · right; left
      by_contra none
      apply hd
      intro i j hij
      by_contra ne
      exact none ⟨i, j, ne, hij⟩
    · obtain ⟨i, rfl⟩ := (mem a).mp ha
      obtain ⟨j, rfl⟩ := (mem b).mp hb
      obtain ⟨l, hl⟩ := (mem _).mp hs
      right; right; left
      refine ⟨hk, i, j, l, ?_, ?_, ?_, hl.symm⟩
      · intro e; subst j; omega
      · intro e; subst l; omega
      · intro e; subst l; omega
    · obtain ⟨j, rfl⟩ := (mem a).mp ha
      right; right; right
      refine ⟨hk, j, pos, ?_, ?_⟩
      · intro i
        obtain ⟨r, hr, he⟩ := sub _ (entry i)
        exact ⟨⟨r, hr⟩, he⟩
      · intro r
        exact (mem _).mp (cover r.val r.isLt)
  · rintro (hz | ⟨i, j, ne, eq⟩ | ⟨hk, i, j, l, ne, _, _, hsum⟩ | ⟨hk, j, pos, sub, cover⟩)
    · exact Or.inl ((mem 0).mpr hz)
    · exact Or.inr (Or.inl fun inj => ne (inj eq))
    · by_cases hz : 0 ∈ z
      · exact Or.inl hz
      by_cases eq : y i = y j
      · exact Or.inr (Or.inl fun inj => ne (inj eq))
      have pos (a : Fin k) : 0 < y a := Nat.pos_of_ne_zero fun e =>
        hz ((mem 0).mpr ⟨a, e⟩)
      right; right; left
      have hs : y i + y j ∈ z := (mem _).mpr ⟨l, hsum.symm⟩
      rcases lt_or_gt_of_ne eq with h | h
      · exact ⟨hk, y i, entry i, pos i, y j, entry j, h, hs⟩
      · rw [Nat.add_comm] at hs
        exact ⟨hk, y j, entry j, pos j, y i, entry i, h, hs⟩
    · right; right; right
      refine ⟨hk, y j, entry j, pos, ?_, ?_⟩
      · intro r hr
        exact (mem _).mpr (cover ⟨r, hr⟩)
      · intro b hb
        obtain ⟨i, rfl⟩ := (mem b).mp hb
        obtain ⟨r, he⟩ := sub i
        exact ⟨r.val, r.isLt, he⟩

private theorem shortTime_sound {k m : ℕ} {z : List ℕ} {y : Fin k → ℕ}
    (p : z.Perm (List.ofFn y)) (bound : ∀ x ∈ z, x ≤ m / scale k)
    (h : shortTime k z = true) : Settled y m := by
  simp only [shortTime, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_iff] at h
  obtain ⟨x, hx, hq, j, _, ha, hg⟩ := h
  have xm : x ≤ m := (bound x hx).trans (Nat.div_le_self _ _)
  right
  refine ⟨denom k * x, Nat.mul_le_mul_left _ xm, hq, numer k + denom k * j, ha, ?_⟩
  intro i
  exact hg (y i) (p.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- A successful test supplies the third alternative of the original
closed-branch predicate, even for an arbitrary normalized and permuted row. -/
theorem shortAt_sound {k m s : ℕ} {row : List ℕ} (hm : 0 < m)
    (h : shortAt k m s row = true) : Rejects k m row := by
  intro x hx
  obtain ⟨u, _, hp⟩ := hx
  let z := row.map (fun v => folded m (v * s))
  let t := u * s % m
  let y := foldedRow x m t
  have p : z.Perm (List.ofFn y) := by
    have p' := hp.map (fun v => folded m (v * s))
    rw [List.map_ofFn] at p'
    refine p'.trans (List.Perm.of_eq ?_)
    apply congrArg List.ofFn
    funext i
    change folded m (folded m (x i * u) * s) = folded m (x i * (u * s % m))
    rw [folded_mul _ _ _ hm, Nat.mul_assoc]
    simp only [folded, Nat.mul_mod_mod]
  simp only [shortAt, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_iff, bne_iff_ne] at h
  obtain ⟨hs, ⟨a, ha, hn⟩, ht⟩ := h
  have bound : ∀ v ∈ z, v ≤ m / scale k := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact hs w hw
  refine ⟨m, dvd_refl _, hm, Or.inr (Or.inr (Or.inl ⟨t, Nat.mod_lt _ hm, ?_, ?_, ?_⟩))⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp (p.mem_iff.mp ha)
    exact ⟨i, fun e => hn (hi.symm.trans e)⟩
  · intro i
    have hi := bound (y i) (p.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    exact (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _)
  · rcases ht with hEx | hTime
    · exact Or.inl ((shortExcluded_iff p).mp hEx)
    · exact shortTime_sound p bound hTime

end Nine.Search
