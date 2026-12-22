import Nine.Definitions.Geometry
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nine

/-- Round the plane's coefficient of the short vector on the common grid 1/m. -/
theorem short_parallel {ι : Type} {v w : ι → ℤ} {δ : ℝ} {R m : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hp : PlaneBound v (δ + 1 / (2 * (R : ℝ))))
    (hf : ¬ Wins v δ) (hsmall : ∀ i, |w i| * R ≤ (m : ℤ))
    (hc : ∃ s : ℤ, ∀ i, w i ≡ s * v i [ZMOD (m : ℤ)]) : ¬ Independent v w := by
  intro hI
  obtain ⟨s, hs⟩ := hc
  obtain ⟨a, b, hab⟩ := hp w hI
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  let n : ℤ := round ((m : ℝ) * b)
  let t : ℝ := a + (s : ℝ) * n / m
  apply hf
  refine ⟨t, ?_⟩
  intro i
  let x : ℝ := (v i : ℝ) * a + (w i : ℝ) * b
  let y : ℝ := (v i : ℝ) * t
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (hs i)
  have hz' : (s : ℝ) * v i - (m : ℝ) * z = (w i : ℝ) := by
    have h : (s : ℝ) * v i - (w i : ℝ) = (m : ℝ) * z := by exact_mod_cast hz
    linarith only [h]
  have hid : x - y - ((-(z * n) : ℤ) : ℝ) =
      ((w i : ℝ) / m) * ((m : ℝ) * b - n) := by
    calc
      _ = (w i : ℝ) * b - ((s : ℝ) * v i - (m : ℝ) * z) * n / m := by
        dsimp [x, y, t]
        rw [Int.cast_neg, Int.cast_mul]
        field_simp
        ring
      _ = _ := by rw [hz']; field_simp
  have hw : |(w i : ℝ)| / m ≤ 1 / (R : ℝ) := by
    rw [div_le_div_iff₀ hm' hR', one_mul]
    exact_mod_cast hsmall i
  have herr : ‖(x : UnitAddCircle) - (y : UnitAddCircle)‖ ≤ 1 / (2 * (R : ℝ)) := by
    rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    refine (round_le _ (-(z * n))).trans ?_
    rw [hid, abs_mul, abs_div, abs_of_pos hm']
    calc
      _ ≤ (1 / (R : ℝ)) * (1 / 2) :=
        mul_le_mul hw (abs_sub_round _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hgood : δ + 1 / (2 * (R : ℝ)) ≤ ‖(x : UnitAddCircle)‖ := hab i
  change δ ≤ ‖(y : UnitAddCircle)‖
  linarith only [hgood, herr, norm_sub_norm_le (x : UnitAddCircle) (y : UnitAddCircle)]

/-- Primitivity makes the residue map injective modulo every positive modulus. -/
theorem primitive_cancel {ι : Type} {v : ι → ℤ}
    (hg : Primitive v) {m s : ℤ} (hm : 0 < m)
    (h : ∀ j, s * v j ≡ 0 [ZMOD m]) : m ∣ s := by
  have hdiv : m / ↑(m.gcd s) ∣ (1 : ℤ) := by
    apply hg
    intro j
    apply Int.modEq_zero_iff_dvd.mp
    apply Int.ModEq.cancel_left_div_gcd (c := s) hm
    simpa only [mul_zero] using h j
  have hmul := Int.mul_dvd_mul_right (m.gcd s : ℤ) hdiv
  rw [Int.ediv_mul_cancel (Int.gcd_dvd_left m s), one_mul] at hmul
  exact dvd_trans hmul (Int.gcd_dvd_right m s)

/-- The bin containing the residue of x in the interval [0,m). -/
private def residueBin {R m : ℕ} (hR : 0 < R) (hm : 0 < m) (x : ℤ) : Fin R :=
  ⟨((x % (m : ℤ) * R) / m).toNat, by
    have hm' : 0 < (m : ℤ) := Nat.cast_pos.mpr hm
    have hR' : 0 < (R : ℤ) := Nat.cast_pos.mpr hR
    apply (Int.toNat_lt
      (Int.ediv_nonneg (mul_nonneg (Int.emod_nonneg x hm'.ne') hR'.le) hm'.le)).mpr
    apply (Int.ediv_lt_iff_lt_mul hm').mpr
    rw [mul_comm (R : ℤ)]
    exact mul_lt_mul_of_pos_right (Int.emod_lt_of_pos x hm') hR'⟩

private theorem same_bin_small {R m : ℕ} (hR : 0 < R) (hm : 0 < m) {x y : ℤ}
    (h : residueBin hR hm x = residueBin hR hm y) :
    |x % (m : ℤ) - y % (m : ℤ)| * R ≤ (m : ℤ) := by
  have hm' : 0 < (m : ℤ) := Nat.cast_pos.mpr hm
  have hR' : 0 < (R : ℤ) := Nat.cast_pos.mpr hR
  let f := fun z : ℤ => z % (m : ℤ) * R
  have hpos (z : ℤ) : 0 ≤ f z / m :=
    Int.ediv_nonneg (mul_nonneg (Int.emod_nonneg z hm'.ne') hR'.le) hm'.le
  have heq : f x / m = f y / m := by
    have ht := congrArg (fun j : Fin R => (j.val : ℤ)) h
    change (((f x / m).toNat : ℤ)) = (((f y / m).toNat : ℤ)) at ht
    rwa [Int.toNat_of_nonneg (hpos x), Int.toNat_of_nonneg (hpos y)] at ht
  have hid : f x - f y = f x % (m : ℤ) - f y % (m : ℤ) := by
    have hx := Int.emod_add_mul_ediv (f x) m
    rw [heq] at hx
    linarith only [hx, Int.emod_add_mul_ediv (f y) m]
  calc
    _ = |(x % (m : ℤ) - y % (m : ℤ)) * R| := by rw [abs_mul, abs_of_pos hR']
    _ = |f x % (m : ℤ) - f y % (m : ℤ)| := by rw [sub_mul, ← hid]
    _ ≤ _ := by
      rw [abs_le]
      constructor <;> linarith only [Int.emod_nonneg (f x) hm'.ne',
        Int.emod_lt_of_pos (f x) hm', Int.emod_nonneg (f y) hm'.ne',
        Int.emod_lt_of_pos (f y) hm']

/-- Pigeonholing the grid multiples omits the coordinate that vanishes modulo m. -/
theorem speed_bound {k R : ℕ} {δ : ℝ} {v : Fin k → ℤ}
    (hR : 0 < R) (hv : Separated v) (hg : Primitive v)
    (hp : PlaneBound v (δ + 1 / (2 * (R : ℝ)))) (hf : ¬ Wins v δ)
    (i : Fin k) : (v i).natAbs ≤ R ^ (k - 1) := by
  let m := (v i).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (hv.1 i)
  have hm' : 0 < (m : ℤ) := Nat.cast_pos.mpr hm
  by_contra h
  have hlt : R ^ (k - 1) < m := lt_of_not_ge h
  let B := {j : Fin k // ¬ j = i}
  have hcard : Fintype.card B = k - 1 := by
    dsimp [B]
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq, Fintype.card_fin]
  let code := fun (a : Fin m) (j : B) => residueBin hR hm ((a.val : ℤ) * v j.val)
  have hrooms : Fintype.card (B → Fin R) < Fintype.card (Fin m) := by
    rw [Fintype.card_fun, hcard, Fintype.card_fin, Fintype.card_fin]
    exact hlt
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt code hrooms
  let s := (a.val : ℤ) - (b.val : ℤ)
  let w := fun j => ((a.val : ℤ) * v j) % (m : ℤ) - ((b.val : ℤ) * v j) % (m : ℤ)
  have hwi : w i = 0 := by
    have hmi : (m : ℤ) ∣ v i := Int.natAbs_dvd.mpr (dvd_refl _)
    have hi (x : Fin m) : ((x.val : ℤ) * v i) % (m : ℤ) = 0 :=
      Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hmi _)
    dsimp [w]
    rw [hi a, hi b, sub_zero]
  have hsmall (j : Fin k) : |w j| * R ≤ (m : ℤ) := by
    by_cases hj : j = i
    · rw [hj, hwi, abs_zero, zero_mul]
      exact hm'.le
    · exact same_bin_small hR hm (congrFun heq ⟨j, hj⟩)
  have hc (j : Fin k) : w j ≡ s * v j [ZMOD (m : ℤ)] := by
    dsimp [w, s]
    rw [sub_mul]
    exact (Int.mod_modEq _ _).sub (Int.mod_modEq _ _)
  have hpar := short_parallel hR hm hp hf hsmall ⟨s, hc⟩
  have hzero (j : Fin k) : w j = 0 := by
    have hdet : v i * w j = v j * w i := by
      by_contra hne
      exact hpar ⟨i, j, hne⟩
    rw [hwi, mul_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (hv.1 i)
  have hdiv : (m : ℤ) ∣ s := by
    apply primitive_cancel hg hm'
    intro j
    rw [← hzero j]
    exact (hc j).symm
  have hmod : (b.val : ℤ) ≡ (a.val : ℤ) [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hdiv
  change (b.val : ℤ) % m = (a.val : ℤ) % m at hmod
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr b.isLt),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a.isLt)] at hmod
  apply hab
  apply Fin.ext
  exact_mod_cast hmod.symm

end Nine
