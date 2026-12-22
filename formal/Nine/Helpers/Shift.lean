import Nine.Definitions.Geometry
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nine

open Finset

/-- Upper bound on the number of shifts lost to one coordinate. -/
def shiftCost (a b d : ℕ) (x : ℤ) : ℕ :=
  if (d : ℤ) ∣ x then 0 else
    let g := Nat.gcd d x.natAbs
    g * ((2 * a * d + (b * g - 1)) / (b * g))

private theorem ceil_cover (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    n ≤ ((n + (q - 1)) / q) * q := by
  have hre : n + (q - 1) = n - 1 + q := by omega
  rw [hre, Nat.add_div_right _ hq, Nat.add_mul, Nat.one_mul]
  have h := Nat.lt_div_mul_add (a := n - 1) hq
  omega

/-- Labels in an interval of length c determine residues modulo d/g.
The quotient by d/g separates the at most g shifts bearing each label. -/
private theorem count_by_labels {d g c : ℕ} {s : Finset ℕ}
    (hd : 0 < d) (hg : g ∣ d) (hs : ∀ j ∈ s, j < d) (u : ℕ → ℤ)
    (hspan : ∀ j ∈ s, ∀ l ∈ s, u j - u l < (c : ℤ))
    (hres : ∀ j l, u j = u l → j ≡ l [MOD d / g]) : s.card ≤ g * c := by
  by_cases hne : s.Nonempty
  · obtain ⟨p, hp, hmin⟩ := s.exists_min_image u hne
    have hprod : g * (d / g) = d := Nat.mul_div_cancel' hg
    have hq : 0 < d / g := Nat.pos_of_ne_zero fun he =>
      hd.ne' (hprod.symm.trans (by rw [he, Nat.mul_zero]))
    have hsize : (range g ×ˢ range c).card = g * c := by rw [card_product, card_range, card_range]
    rw [← hsize]
    refine card_le_card_of_injOn (fun j => (j / (d / g), (u j - u p).toNat)) ?_ ?_
    · intro j hj
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul hq).mpr
        rw [hprod]
        exact hs j hj
      · apply mem_range.mpr
        exact (Int.toNat_lt (sub_nonneg.mpr (hmin j hj))).mpr (hspan j hj p hp)
    · intro j hj l hl he
      have hquot : j / (d / g) = l / (d / g) := congrArg Prod.fst he
      have ht := congrArg (fun z : ℕ × ℕ => (z.2 : ℤ)) he
      change ((u j - u p).toNat : ℤ) = ((u l - u p).toNat : ℤ) at ht
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hmin j hj)),
          Int.toNat_of_nonneg (sub_nonneg.mpr (hmin l hl))] at ht
      have hmod : j % (d / g) = l % (d / g) := hres j l (by linarith only [ht])
      calc
        j = j % (d / g) + d / g * (j / (d / g)) := (Nat.mod_add_div j _).symm
        _ = l := by rw [hmod, hquot, Nat.mod_add_div]
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- At a fixed time, bound the number of bad shifts for one signed speed. -/
private theorem lost_shifts_le {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (x : ℤ) (t : ℝ) (ht : (d : ℤ) ∣ x →
      (a : ℝ) / b ≤ ‖(((x : ℝ) * t) : UnitAddCircle)‖)
    {s : Finset ℕ} (hs : ∀ j ∈ s, j < d)
    (hbad : ∀ j ∈ s, ‖(((x : ℝ) * (t + (j : ℝ) / (d : ℝ))) : UnitAddCircle)‖ < (a : ℝ) / b) :
    s.card ≤ shiftCost a b d x := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hx : (d : ℤ) ∣ x
  · have hempty : s = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨j, hj⟩
      have hz : (((x : ℝ) * ((j : ℝ) / (d : ℝ))) : UnitAddCircle) = 0 := by
        obtain ⟨z, hz⟩ := hx
        apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
        refine ⟨z * j, ?_⟩
        rw [zsmul_eq_mul, mul_one, hz, Int.cast_mul, Int.cast_mul,
          Int.cast_natCast, Int.cast_natCast]
        field_simp
      have hj' := hbad j hj
      rw [mul_add, AddCircle.coe_add, hz, add_zero] at hj'
      exact (not_lt_of_ge (ht hx)) hj'
    rw [hempty, card_empty]
    exact Nat.zero_le _
  let g := Nat.gcd d x.natAbs
  let c := (2 * a * d + (b * g - 1)) / (b * g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hg' : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hprod : 2 * a * d ≤ c * (b * g) :=
    ceil_cover _ _ (Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two ha) hd) (Nat.mul_pos hb hg)
  let phase := fun j : ℕ => (x : ℝ) * (t + (j : ℝ) / (d : ℝ))
  let u := fun j : ℕ => (x * j - (d : ℤ) * round (phase j)) / (g : ℤ)
  have hu (j : ℕ) : u j * g = x * j - (d : ℤ) * round (phase j) := by
    apply Int.ediv_mul_cancel
    apply dvd_sub
    · exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _
    · exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hgd) _
  have hu' (j : ℕ) : (u j : ℝ) * g =
      (phase j - round (phase j)) * d - (x : ℝ) * t * d := by
    have hcast : (u j : ℝ) * g = (x : ℝ) * j - (d : ℝ) * round (phase j) := by
      exact_mod_cast hu j
    rw [hcast]
    dsimp [phase]
    field_simp
    ring
  have herr (j : ℕ) (hj : j ∈ s) :
      -((a : ℝ) / b) < phase j - round (phase j) ∧
        phase j - round (phase j) < (a : ℝ) / b := by
    apply abs_lt.mp
    simpa only [phase, UnitAddCircle.norm_eq] using hbad j hj
  rw [shiftCost, ite_eq_right hx]
  apply count_by_labels (c := c) hd hgd hs u
  · intro j hj l hl
    have hdif : (phase j - round (phase j)) - (phase l - round (phase l)) <
        ((a : ℝ) + a) / b := by
      rw [add_div]
      linarith only [(herr j hj).2, (herr l hl).1]
    have hscale : ((u j : ℝ) - u l) * ((b : ℝ) * g) < c * ((b : ℝ) * g) := by
      calc
        _ = ((u j : ℝ) * g - (u l : ℝ) * g) * b := by ring
        _ = ((phase j - round (phase j)) - (phase l - round (phase l))) * b * d := by
          rw [hu', hu']
          ring
        _ < ((a : ℝ) + a) * d := mul_lt_mul_of_pos_right ((lt_div_iff₀ hb').mp hdif) hd'
        _ = 2 * (a : ℝ) * d := by ring
        _ ≤ _ := by exact_mod_cast hprod
    have hh := (mul_lt_mul_iff_left₀ (mul_pos hb' hg')).mp hscale
    exact_mod_cast hh
  · intro j l hul
    have hcong : x * j ≡ x * l [ZMOD (d : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨round (phase l) - round (phase j), ?_⟩
      have hj := hu j
      rw [hul] at hj
      rw [mul_sub]
      linarith only [hj, hu l]
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_ediv]
    simpa only [g, Int.gcd_eq_natAbs, Int.natAbs_natCast] using
      hcong.cancel_left_div_gcd (Nat.cast_pos.mpr hd)

/-- If the total loss is smaller than d, a common shift j/d survives. -/
theorem wins_of_shift {k a b d : ℕ} {v : Fin k → ℤ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (ht : ∃ t : ℝ, ∀ i, (d : ℤ) ∣ v i →
      (a : ℝ) / b ≤ ‖(((v i : ℝ) * t) : UnitAddCircle)‖)
    (hc : (∑ i, shiftCost a b d (v i)) < d) : Wins v ((a : ℝ) / b) := by
  classical
  obtain ⟨t, ht⟩ := ht
  let bad := fun i => (range d).filter fun j : ℕ =>
    ‖(((v i : ℝ) * (t + (j : ℝ) / (d : ℝ))) : UnitAddCircle)‖ < (a : ℝ) / b
  have hloss (i : Fin k) : (bad i).card ≤ shiftCost a b d (v i) := by
    apply lost_shifts_le ha hb hd (v i) t (ht i)
    · exact fun _ hj => mem_range.mp (mem_filter.mp hj).1
    · exact fun _ hj => (mem_filter.mp hj).2
  have hsize : (univ.biUnion bad).card < (range d).card := by
    calc
      _ ≤ ∑ i, (bad i).card := card_biUnion_le
      _ ≤ ∑ i, shiftCost a b d (v i) := sum_le_sum fun i _ => hloss i
      _ < d := hc
      _ = _ := (card_range d).symm
  obtain ⟨j, hj, hmiss⟩ := exists_mem_notMem_of_card_lt_card hsize
  refine ⟨t + (j : ℝ) / d, ?_⟩
  intro i
  apply le_of_not_gt
  intro hi
  exact hmiss (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hj, hi⟩⟩)

end Nine
