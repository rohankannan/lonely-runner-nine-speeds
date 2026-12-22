import Nine.Helpers.Coalescence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
A rational family of dimension r + 1 contains a positive vector on which
at least r + 1 coordinates equal 1. Mark these contacts one at a time.
The resulting vector has at most k − r distinct entries. Clearing its
denominators lets us use the earlier induction rows.
-/

open Finset
namespace Nine

variable {k r : ℕ} {v : Fin k → ℤ} {w : Fin r → Fin k → ℤ}

private abbrev Coeff (r : ℕ) := ℚ × (Fin r → ℚ)

/-- Evaluate the rational combination on a selected collection of rows. -/
private def familyEval (v : Fin k → ℤ) (w : Fin r → Fin k → ℤ)
    {ι : Type} (f : ι → Fin k) : Coeff r →ₗ[ℚ] (ι → ℚ) where
  toFun c i := c.1 * (v (f i) : ℚ) + ∑ j, c.2 j * (w j (f i) : ℚ)
  map_add' c d := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' a c := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, mul_add, mul_sum, mul_assoc]

/-- A nonzero change of coefficients fixes all currently marked coordinates.
Orient it to make at least one coordinate decrease when subtracted. -/
private theorem family_direction
    (hli : ∀ a : ℚ, ∀ b : Fin r → ℚ, (∀ i, a * (v i : ℚ) +
      ∑ j, b j * (w j i : ℚ) = 0) → a = 0 ∧ ∀ j, b j = 0)
    (S : Finset (Fin k)) (hs : S.card < r + 1) :
    ∃ d : Coeff r, (∀ i ∈ S, familyEval v w id d i = 0) ∧
      ∃ i, 0 < familyEval v w id d i := by
  let L := familyEval v w (fun i : S => i.val)
  have hdim : Module.finrank ℚ (S → ℚ) < Module.finrank ℚ (Coeff r) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨d, hd, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  have hz (i : Fin k) (hi : i ∈ S) : familyEval v w id d i = 0 :=
    congrFun (LinearMap.mem_ker.mp hd) ⟨i, hi⟩
  have hne : ∃ i, familyEval v w id d i ≠ 0 := by
    by_contra! he
    obtain ⟨ha,hb⟩ := hli d.1 d.2 he
    exact hn (Prod.ext ha (funext hb))
  obtain ⟨i, hi⟩ := hne
  rcases lt_or_gt_of_ne hi with h | h
  · refine ⟨-d, fun j hj => ?_, i, ?_⟩
    · rw [map_neg, Pi.neg_apply, hz j hj, neg_zero]
    · rw [map_neg, Pi.neg_apply]
      exact neg_pos.mpr h
  · exact ⟨d, hz, i, h⟩

/-- Subtract as far as the first contact with the lower bound 1. -/
private theorem first_contact (p q : Fin k → ℚ) (hp : ∀ i, 1 ≤ p i)
    (hq : ∃ i, 0 < q i) :
    ∃ (t : ℚ) (i : Fin k), 0 < q i ∧ p i - t * q i = 1 ∧
      ∀ j, 1 ≤ p j - t * q j := by
  let S := univ.filter (fun i => 0 < q i)
  obtain ⟨i₀, hi₀⟩ := hq
  let ratio (i : Fin k) := (p i - 1) / q i
  obtain ⟨i, hi, hm⟩ := S.exists_min_image ratio
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hqi : 0 < q i := (mem_filter.mp hi).2
  have hti : 0 ≤ ratio i := div_nonneg (sub_nonneg.mpr (hp i)) hqi.le
  refine ⟨ratio i, i, hqi, ?_, ?_⟩
  · rw [show ratio i * q i = p i - 1 from div_mul_cancel₀ _ hqi.ne']
    ring
  · intro j
    rcases lt_or_ge 0 (q j) with hj | hj
    · have h : ratio i * q j ≤ p j - 1 :=
        (le_div_iff₀ hj).mp (hm j (mem_filter.mpr ⟨mem_univ _, hj⟩))
      linarith only [h]
    · linarith only [hp j, mul_nonpos_of_nonneg_of_nonpos hti hj]

/-- Induct on a marked subset of contacts. An already tight but unmarked
coordinate may be used even if the step length is zero. -/
private theorem many_contacts (hv : Eligible v)
    (hli : ∀ a : ℚ, ∀ b : Fin r → ℚ, (∀ i, a * (v i : ℚ) +
      ∑ j, b j * (w j i : ℚ) = 0) → a = 0 ∧ ∀ j, b j = 0)
    (n : ℕ) (hn : n ≤ r + 1) :
    ∃ (c : Coeff r) (S : Finset (Fin k)),
      S.card = n ∧ (∀ i, 1 ≤ familyEval v w id c i) ∧
        ∀ i ∈ S, familyEval v w id c i = 1 := by
  induction n with
  | zero =>
    refine ⟨(1, 0), ∅, card_empty, fun i => ?_, by simp⟩
    have h : (1 : ℤ) ≤ v i := hv.pos i
    change 1 ≤ (1 : ℚ) * v i + ∑ j, (0 : Fin r → ℚ) j * w j i
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, one_mul, add_zero]
    exact_mod_cast h
  | succ n ih =>
    obtain ⟨c, S, hc, hp, hs⟩ := ih (by omega)
    obtain ⟨d, hz, hq⟩ := family_direction hli S (by omega)
    obtain ⟨t, i, hi, he, hnew⟩ :=
      first_contact (familyEval v w id c) (familyEval v w id d) hp hq
    have hnot : i ∉ S := fun h => hi.ne' (hz i h)
    refine ⟨c - t • d, insert i S, by rw [card_insert_of_notMem hnot, hc], ?_, ?_⟩
    · intro j
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact hnew j
    · intro j hj
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hj with rfl | hj
      · exact he
      · rw [hz j hj, mul_zero, sub_zero, hs j hj]


private theorem clear_family (p : Fin k → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ y : Fin k → ℤ, ∀ i, (y i : ℚ) = D * p i := by
  let D := ∏ i, (p i).den
  have hd : 0 < D := Finset.prod_pos (fun i _ => (p i).den_pos)
  have div (i : Fin k) : (p i).den ∣ D :=
    dvd_prod_of_mem (fun i => (p i).den) (mem_univ i)
  choose m hm using div
  refine ⟨D, hd, fun i => (m i : ℤ) * (p i).num, fun i => ?_⟩
  rw [hm i, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm ((p i).den : ℚ),
    mul_assoc, Rat.den_mul_eq_num]

/-- The marked rows all contribute just one value to the image. -/
private theorem contact_card {y : Fin k → ℤ} {D : ℤ} (S : Finset (Fin k))
    (hs : S.card = r + 1) (he : ∀ i ∈ S, y i = D) : (univ.image y).card ≤ k - r := by
  have hsub : univ.image y ⊆ insert D ((univ \ S).image y) := by
    apply image_subset_iff.mpr
    intro i hi
    by_cases h : i ∈ S
    · exact mem_insert.mpr (Or.inl (he i h))
    · exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,h⟩)))
  have hsk : S.card ≤ k := by simpa using card_le_card (subset_univ S)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ((univ \ S).image y).card + 1 := card_insert_le _ _
    _ ≤ (univ \ S).card + 1 := Nat.add_le_add_right card_image_le _
    _ = k - r := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
      omega

private theorem small_goal {j n : ℕ} (hj : j ≤ n) (hn : n ≤ 7) : goal n ≤ goal j := by
  simp only [goal, numer, denom, ite_eq_right (show n ≠ 8 by omega),
    ite_eq_right (show j ≠ 8 by omega), ite_eq_right (show n ≠ 9 by omega),
    ite_eq_right (show j ≠ 9 by omega), Nat.cast_one]
  exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (Nat.add_le_add_right hj 1))

/-- Clearance from a rational (r + 1)-dimensional family of directions.
When r ≥ 2 the reduced family has at most seven distinct speeds. -/
theorem family_bound {k r : ℕ} {v : Fin k → ℤ} {w : Fin r → Fin k → ℤ}
    (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (hr : 2 ≤ r) (hrk : r < k) (he : Earlier k)
    (hv : Eligible v)
    (hli : ∀ a : ℚ, ∀ b : Fin r → ℚ, (∀ i, a * (v i : ℚ) +
      ∑ j, b j * (w j i : ℚ) = 0) → a = 0 ∧ ∀ j, b j = 0) :
    ∃ a : ℝ, ∃ b : Fin r → ℝ, ∀ i,
      goal (k - r) ≤ ‖(((v i : ℝ) * a + ∑ j, (w j i : ℝ) * b j : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨c, S, hs, hp, hmark⟩ := many_contacts hv hli (r + 1) le_rfl
  obtain ⟨D, hd, y, hy⟩ := clear_family (familyEval v w id c)
  have hypos (i : Fin k) : 0 < y i := by
    have h : (0 : ℚ) < y i := by
      rw [hy]
      exact mul_pos (Nat.cast_pos.mpr hd) (lt_of_lt_of_le zero_lt_one (hp i))
    exact_mod_cast h
  have hyS (i : Fin k) (hi : i ∈ S) : y i = D := by
    have h := hy i
    rw [hmark i hi, mul_one] at h
    exact_mod_cast h
  let T := univ.image y
  have ht : T.card ≤ k - r := contact_card S hs hyS
  have mem (i : Fin k) : y i ∈ T := mem_image_of_mem _ (mem_univ i)
  have htne : T.Nonempty := ⟨_, mem ⟨0, by omega⟩⟩
  have htpos (x : ℤ) (hx : x ∈ T) : 0 < x := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hypos i
  obtain ⟨t, hw⟩ := earlier_set he htne (by omega) h₂ htpos (by omega)
  refine ⟨(c.1 : ℝ) * D * t, fun j => (c.2 j : ℝ) * D * t, fun i => ?_⟩
  have heq : (y i : ℝ) = D * ((c.1 : ℝ) * v i + ∑ j, (c.2 j : ℝ) * w j i) := by
    have h : (y i : ℚ) = D * (c.1 * v i + ∑ j, c.2 j * w j i) := hy i
    exact_mod_cast h
  have hsum : (∑ j, (w j i : ℝ) * ((c.2 j : ℝ) * D * t)) =
      (D : ℝ) * (∑ j, (c.2 j : ℝ) * w j i) * t := by
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  have heval : (v i : ℝ) * ((c.1 : ℝ) * D * t) +
      (∑ j, (w j i : ℝ) * ((c.2 j : ℝ) * D * t)) = (y i : ℝ) * t := by
    rw [heq, hsum]
    ring
  rw [heval]
  exact (small_goal ht (by omega)).trans (hw _ (mem i))

end Nine
