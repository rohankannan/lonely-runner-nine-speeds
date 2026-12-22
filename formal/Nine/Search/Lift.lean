import Nine.Search.Rows
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.ModEq

/-!
The two possible unsigned residues above a folded residue x modulo m are
x and m−x. At even m a unit multiplier can keep a leading 1 fixed.
-/

namespace Nine.Search

variable {k m : ℕ} {x : Fin k → ℕ} {r : List ℕ}

theorem folded_mod {m a b : ℕ} (h : a ≡ b [MOD m]) : folded m a = folded m b := by
  change a % m = b % m at h
  rw [folded, folded, h]

theorem folded_le (m n : ℕ) : 2 * folded m n ≤ m := by
  unfold folded
  omega

theorem folded_dbl {m : ℕ} (hm : 0 < m) (a : ℕ) :
    folded (2*m) a = folded m a ∨ folded (2*m) a = m - folded m a := by
  have hd : m ∣ 2*m := dvd_mul_left _ _
  have h := Nat.mod_lt a (show 0 < 2*m by omega)
  have he : a % m = a % (2*m) % m := (Nat.mod_mod_of_dvd _ hd).symm
  unfold folded
  rw [he]
  by_cases ha : a % (2*m) < m
  · rw [Nat.mod_eq_of_lt ha]
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt ha),
    Nat.mod_eq_of_lt (show a % (2*m) - m < m by omega)]
  omega

theorem folded_shift {m : ℕ} (hm : 0 < m) (a : ℕ) :
    folded (2*m) (a + m) = m - folded (2*m) a := by
  have h := Nat.mod_lt a (show 0 < 2*m by omega)
  unfold folded
  rw [← Nat.mod_add_mod]
  by_cases ha : a % (2*m) + m < 2*m
  · rw [Nat.mod_eq_of_lt ha]
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt ha),
    Nat.mod_eq_of_lt (show a % (2*m) + m - 2*m < 2*m by omega)]
  omega

theorem fold_gcd (hm : 0 < m) (a : ℕ) : Nat.gcd (folded m a) m = Nat.gcd a m := by
  have hh : (a % m).gcd m = a.gcd m := (Nat.ModEq.gcd_eq (Nat.mod_mod a m))
  unfold folded
  rcases le_total (a % m) (m - a % m) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h, ← Nat.gcd_sub_self_right (show m - a % m ≤ m by omega),
    Nat.sub_sub_self (Nat.mod_lt a hm).le, Nat.gcd_sub_self_left (Nat.mod_lt a hm).le,
    Nat.gcd_comm]
  exact hh

@[simp] theorem child_length (m : ℕ) (r : List ℕ) (j : ℕ) :
    (child m r j).length = r.length := by
  induction r generalizing j with
  | nil => rfl
  | cons _ _ ih => simp [child,ih]

theorem child_exists {α : Type} (r : List α) (f g : α → ℕ)
    (h : ∀ i, g i = f i ∨ g i = m - f i) :
    ∃ j < 2^r.length, child m (r.map f) j = r.map g := by
  induction r with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a r ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [List.length_cons, pow_succ]
    rcases h a with ha|ha
    · refine ⟨2*j, by omega, ?_⟩
      simp only [List.map_cons, child, show 2*j%2 = 0 by omega,
        show 2*j/2 = j by omega, ite_true, he, ha]
    · refine ⟨2*j+1, by omega, ?_⟩
      simp only [List.map_cons, child, show (2*j+1)%2 ≠ 0 by omega,
        show (2*j+1)/2 = j by omega, ite_false, he, ha]

theorem row_order {f : Fin k → ℕ} (h : r.Perm (List.ofFn f)) :
    ∃ l : List (Fin k), r = l.map f ∧ l.Perm (List.ofFn id) := by
  change Relation.Comp (fun a b => a = List.map f b) List.Perm r (List.ofFn id)
  rw [List.eq_map_comp_perm]
  simpa only [List.map_ofFn, Function.comp_id] using h

theorem ordered_rep {l : List (Fin k)} (hl : l.Perm (List.ofFn id)) {u : ℕ}
    (hu : Nat.Coprime u m) :
    Represents x m (l.map (foldedRow x m u)) := by
  refine ⟨u, hu, ?_⟩
  simpa only [List.map_ofFn, Function.comp_id] using hl.map (foldedRow x m u)

theorem odd_multiplier {u : ℕ} (hu : Nat.Coprime u m) :
    ∃ w, Nat.Coprime w (2*m) ∧ w ≡ u [MOD m] := by
  by_cases h : Odd u
  · exact ⟨u, (Nat.coprime_two_right.mpr h).mul_right hu, Nat.ModEq.refl _⟩
  have hodd : Odd m := by
    rw [Nat.odd_iff]
    rw [Nat.odd_iff] at h
    by_contra hne
    have hd : 2 ∣ u.gcd m := Nat.dvd_gcd (by omega) (by omega)
    exact (by decide : ¬ 2 ∣ 1) (hu ▸ hd)
  have hsum : Odd (u + m) := by rw [Nat.odd_iff] at *; omega
  exact ⟨u+m, (Nat.coprime_two_right.mpr hsum).mul_right (Nat.coprime_add_self_left.mpr hu),
    Nat.add_mod_right _ _⟩

theorem Represents.lift (hm : 0 < m) (h : Represents x m r) :
    ∃ j < 2^r.length, Represents x (2*m) (child m r j) := by
  obtain ⟨u, hu, hr⟩ := h
  obtain ⟨w,hw,hwu⟩ := odd_multiplier hu
  obtain ⟨l,rfl,hl⟩ := row_order hr
  have hw' : foldedRow x m u = foldedRow x m w := by
    funext i
    exact folded_mod (hwu.symm.mul_left (x i))
  obtain ⟨j,hj,he⟩ := child_exists (m := m) l (foldedRow x m w)
    (foldedRow x (2*m) w) (fun i => folded_dbl hm _)
  rw [List.length_map, hw']
  exact ⟨j,hj,he.symm ▸ ordered_rep hl hw⟩

theorem multiplier_keep_one {u a : ℕ} (hm : 0 < m) (h₂ : 2 ∣ m)
    (hu : Nat.Coprime u m) (ha : folded m (a*u) = 1) :
    ∃ w, Nat.Coprime w (2*m) ∧ w ≡ u [MOD m] ∧ folded (2*m) (a*w) = 1 := by
  have keep {v} (hv : Nat.Coprime v m) : Nat.Coprime v (2*m) :=
    (hv.of_dvd_right h₂).mul_right hv
  rcases folded_dbl hm (a*u) with hh|hh
  · exact ⟨u,keep hu,Nat.ModEq.refl _,hh.trans ha⟩
  have hac : Nat.Coprime (a*u) m := by
    rw [Nat.Coprime, ← fold_gcd hm, ha, Nat.gcd_one_left]
  have haodd := Nat.coprime_two_right.mp (hac.of_dvd_left (dvd_mul_right _ _) |>.of_dvd_right h₂)
  refine ⟨u+m,keep (Nat.coprime_add_self_left.mpr hu),Nat.add_mod_right _ _,?_⟩
  have he : a * (u+m) ≡ a*u+m [MOD 2*m] := by
    obtain ⟨z,hz⟩ := haodd
    rw [mul_add]
    apply Nat.ModEq.add_left
    rw [hz, add_mul, one_mul, mul_right_comm]
    rw [add_comm]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [folded_mod he, folded_shift hm, hh, ha]
  omega

theorem Represents.lift_one (hm : 0 < m) (h₂ : 2 ∣ m) (h : Represents x m (1::r)) :
    ∃ j < 2^r.length, Represents x (2*m) (1::child m r j) := by
  obtain ⟨u, hu, hr⟩ := h
  obtain ⟨l,hl,horder⟩ := row_order hr
  cases l with
  | nil => simp at hl
  | cons a l =>
    obtain ⟨ha,hr'⟩ := List.cons.inj hl
    obtain ⟨w,hw,hwu,hone⟩ := multiplier_keep_one hm h₂ hu (a := x a) ha.symm
    have hw' : foldedRow x m u = foldedRow x m w := by
      funext i
      exact folded_mod (hwu.symm.mul_left (x i))
    obtain ⟨j,hj,he⟩ := child_exists (m := m) l (foldedRow x m w)
      (foldedRow x (2*m) w) (fun i => folded_dbl hm _)
    rw [hr', List.length_map, hw']
    refine ⟨j,hj,?_⟩
    rw [he]
    have hnew := ordered_rep (x:=x) horder hw
    change foldedRow x (2*m) w a = 1 at hone
    rwa [List.map_cons, hone] at hnew

end Nine.Search
