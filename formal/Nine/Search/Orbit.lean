import Nine.Search.Branch
import Mathlib.Data.Nat.Find

/-!
Normalize a candidate by choosing two of its residues with the smallest
nontrivial folded quotient. The checker verifies the units it needs, so
primality is unnecessary as a separate hypothesis.
-/

namespace Nine.Search

variable {k p b : ℕ} {x : Fin k → ℕ} {r : List ℕ}

theorem unit_at {y : ℕ} (hu : unitsOK p = true) (h : 0 < y ∧ y < width p) :
    Nat.Coprime (reciprocal p y) p ∧ folded p (y * reciprocal p y) = 1 := by
  unfold width at h
  have ht := List.all_eq_true.mp hu (y-1) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ y), Bool.and_eq_true, beq_iff_eq,
    Nat.coprime_iff_gcd_eq_one] using ht

def Compatible (p b : ℕ) (r : List ℕ) :=
  ∀ y ∈ r, ∀ z ∈ r, compatible p b y z = true

theorem Represents.range (hp : 0 < p) (hi : Input p x) (hr : Represents x p r)
    (y : ℕ) (hy : y ∈ r) : 0 < y ∧ y < width p := by
  obtain ⟨u,hu,hperm⟩ := hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hy)
  unfold foldedRow width
  constructor
  · by_contra! hh
    have hg := fold_gcd hp (x j * u)
    rw [show folded p (x j*u) = 0 by omega, Nat.gcd_zero_left, hu.gcd_mul_right_cancel] at hg
    exact hi.nonzero _ (Nat.gcd_eq_right_iff_dvd.mp hg.symm)
  have := folded_le p (x j*u)
  omega

theorem Represents.length (hr : Represents x p r) : r.length = k := by
  obtain ⟨_,_,h⟩ := hr
  exact h.length_eq.trans List.length_ofFn

def Positioned (x : Fin k → ℕ) (p b : ℕ) : Prop :=
  1 < b ∧ ∃ r, Represents x p r ∧ 1 ∈ r ∧ b ∈ r

theorem position_exists (hp : 0 < p) (hk : 0 < k)
    (hu : unitsOK p = true) (hgrid : pass (numer k * p) (denom k) p (p/2) 1 = true)
    (hi : Input p x) (hf : ¬ Killed x (top p)) :
    ∃ b, Positioned x p b := by
  let l := List.ofFn (foldedRow x p 1)
  have hr : Represents x p l := ⟨1, Nat.coprime_one_left _, List.Perm.refl _⟩
  let i : Fin k := ⟨0,hk⟩
  let y := foldedRow x p 1 i
  have hy : y ∈ l := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨hu',he⟩ := unit_at hu (hr.range hp hi y hy)
  have hn := hr.rescale hp hu'
  have h1 : 1 ∈ rescale p (reciprocal p y) l :=
    List.mem_map.mpr ⟨y,hy,he⟩
  by_contra! h
  apply hf
  apply Killed.mono _ (dvd_mul_right p (2^16))
  apply grid_reject (s:=p/2) hp _ x hn
  intro z hz
  have hpos := (hn.range hp hi z hz).1
  have hz' : z = 1 := by
    by_contra ne
    exact h z ⟨by omega,_,hn,h1,hz⟩
  rw [hz']
  rwa [pass, Nat.ble_eq] at hgrid

theorem position_min (hp : 0 < p) (hk : 0 < k)
    (hu : unitsOK p = true) (hgrid : pass (numer k * p) (denom k) p (p/2) 1 = true)
    (hi : Input p x) (hf : ¬ Killed x (top p)) :
    ∃ b r, 1 < b ∧ b < width p ∧ Represents x p (b::1::r) ∧ Compatible p b (b::1::r) := by
  classical
  let hex := position_exists hp hk hu hgrid hi hf
  let b := Nat.find hex
  obtain ⟨hb,l,hl,h1,hmem⟩ := Nat.find_spec hex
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
  refine ⟨b,_,hb,(hl.range hp hi _ hmem).2,hl.perm hperm,?_⟩
  intro y hy z hz
  have hyl := hperm.mem_iff.mpr hy
  have hzl := hperm.mem_iff.mpr hz
  rw [compatible, Bool.and_eq_true]
  exact ⟨hmin _ hyl _ hzl,hmin _ hzl _ hyl⟩

end Nine.Search
