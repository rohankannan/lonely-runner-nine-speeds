import Nine.Definitions.Geometry

/-!
A repeated coordinate in a two-dimensional family of integer vectors.
All changes of parameter below are integral. The determinant need only be nonzero.
-/

namespace Nine
namespace MergeNine

abbrev Row := Fin 9 → ℤ

def lin (x y : Row) (a b : ℤ) : Row := fun i => a * x i + b * y i

def signed (s x : Row) : Row := fun i => s i * x i

/-- The fixed nondegeneracy conditions, together with the contrary assumption
that every repeated line without a zero has the exceptional consecutive pattern. -/
structure Frame (x y : Row) : Prop where
  nz : ∀ i, x i = 0 → y i ≠ 0
  pair : ∀ i j, i ≠ j → ∀ s t : ℤ, |s| = 1 → |t| = 1 →
    s * x i + t * x j = 0 → s * y i + t * y j ≠ 0
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∀ s t u : ℤ, |s| = 1 → |t| = 1 → |u| = 1 →
    s * x i + t * x j + u * x k = 0 → s * y i + t * y j + u * y k ≠ 0
  rigid : ∀ a b, Merge (lin x y a b) → Consecutive (lin x y a b)

variable {x y : Row}

theorem frame_of (hx : Separated x) (ht : NoTriple x)
    (hr : ∀ a b, Merge (lin x y a b) → Consecutive (lin x y a b)) :
    Frame x y where
  nz i hi := (hx.1 i hi).elim
  pair i j hij s t hs ht' eq := by
    have heq : s * x i = -(t * x j) := by omega
    have hab := congrArg (fun z : ℤ => |z|) heq
    simp only [abs_mul, abs_neg, hs, ht', one_mul] at hab
    exact (hij (hx.2 hab)).elim
  triple i j k hij hik hjk s t u hs ht' hu eq :=
    (ht i j k hij hik hjk s t u hs ht' hu eq).elim
  rigid := hr

theorem det_zero {a b c d p q : ℤ} (hd : a * d - b * c ≠ 0)
    (h : a * p + b * q = 0) (h' : c * p + d * q = 0) : p = 0 ∧ q = 0 := by
  have hp : (a * d - b * c) * p = 0 := by
    calc
      _ = d * (a * p + b * q) - b * (c * p + d * q) := by ring
      _ = 0 := by rw [h, h']; ring
  have hq : (a * d - b * c) * q = 0 := by
    calc
      _ = a * (c * p + d * q) - c * (a * p + b * q) := by ring
      _ = 0 := by rw [h, h']; ring
  exact ⟨(mul_eq_zero.mp hp).resolve_left hd, (mul_eq_zero.mp hq).resolve_left hd⟩

theorem lin_pair (x y : Row) (a b s t : ℤ) (i j : Fin 9) :
    s * lin x y a b i + t * lin x y a b j =
      a * (s * x i + t * x j) + b * (s * y i + t * y j) := by
  unfold lin
  ring

theorem lin_triple (x y : Row) (a b s t u : ℤ) (i j k : Fin 9) :
    s * lin x y a b i + t * lin x y a b j + u * lin x y a b k =
      a * (s * x i + t * x j + u * x k) +
      b * (s * y i + t * y j + u * y k) := by
  unfold lin
  ring

theorem Frame.rebase (h : Frame x y) (a b c d : ℤ) (hd : a * d - b * c ≠ 0) :
    Frame (lin x y a b) (lin x y c d) where
  nz i hi hi' := by
    obtain ⟨p, q⟩ := det_zero hd hi hi'
    exact h.nz i p q
  pair i j hij s t hs ht hi hi' := by
    rw [lin_pair] at hi hi'
    obtain ⟨p, q⟩ := det_zero hd hi hi'
    exact h.pair i j hij s t hs ht p q
  triple i j k hij hik hjk s t u hs ht hu hi hi' := by
    rw [lin_triple] at hi hi'
    obtain ⟨p, q⟩ := det_zero hd hi hi'
    exact h.triple i j k hij hik hjk s t u hs ht hu p q
  rigid e f := by
    have he : lin (lin x y a b) (lin x y c d) e f =
        lin x y (e * a + f * c) (e * b + f * d) := by
      funext i
      unfold lin
      ring
    rw [he]
    exact h.rigid _ _

theorem Frame.sign (h : Frame x y) (s : Row) (hs : ∀ i, |s i| = 1) :
    Frame (signed s x) (signed s y) where
  nz i hi hi' := by
    have hsi : s i ≠ 0 := by simpa [abs_eq_zero] using (show |s i| ≠ 0 by rw [hs]; decide)
    unfold signed at hi hi'
    exact h.nz i ((mul_eq_zero.mp hi).resolve_left hsi) ((mul_eq_zero.mp hi').resolve_left hsi)
  pair i j hij a b ha hb hi hi' := by
    apply h.pair i j hij (a * s i) (b * s j) (by rw [abs_mul, ha, hs]; decide)
      (by rw [abs_mul, hb, hs]; decide)
    · simpa only [mul_assoc, signed] using hi
    · simpa only [mul_assoc, signed] using hi'
  triple i j k hij hik hjk a b c ha hb hc hi hi' := by
    apply h.triple i j k hij hik hjk (a * s i) (b * s j) (c * s k)
      (by rw [abs_mul, ha, hs]; decide) (by rw [abs_mul, hb, hs]; decide)
      (by rw [abs_mul, hc, hs]; decide)
    · simpa only [mul_assoc, signed] using hi
    · simpa only [mul_assoc, signed] using hi'
  rigid a b hm := by
    have he (i : Fin 9) : |lin (signed s x) (signed s y) a b i| = |lin x y a b i| := by
      have hmul : lin (signed s x) (signed s y) a b i = s i * lin x y a b i := by
        unfold lin signed
        ring
      rw [hmul, abs_mul, hs, one_mul]
    have hm' : Merge (lin x y a b) := by
      constructor
      · intro i hz
        apply hm.1 i
        exact abs_eq_zero.mp (by rw [he, hz, abs_zero])
      · intro hinj
        apply hm.2
        intro i j heq
        apply hinj
        simpa only [he] using heq
    have hc := h.rigid a b hm'
    unfold Consecutive at hc ⊢
    simpa only [he] using hc

@[simp] theorem lin_one_zero (x y : Row) : lin x y 1 0 = x := by
  funext i
  simp [lin]

@[simp] theorem lin_zero_one (x y : Row) : lin x y 0 1 = y := by
  funext i
  simp [lin]

theorem Frame.left (h : Frame x y) : Merge x → Consecutive x := by
  simpa using h.rigid 1 0

theorem Frame.right (h : Frame x y) : Merge y → Consecutive y := by
  simpa using h.rigid 0 1

theorem Frame.swap (h : Frame x y) : Frame y x := by
  simpa using h.rebase 0 1 1 0 (by decide)


/-- Magnitudes divided by their common unit. -/
structure Scale (x : Row) where
  d : ℤ
  r : Row
  pos : 0 < d
  lo : ∀ i, 1 ≤ r i
  hi : ∀ i, r i ≤ 8
  eqn : ∀ i, |x i| = r i * d
  onto : ∀ t : ℤ, 1 ≤ t → t ≤ 8 → ∃ i, r i = t

theorem scale_of (hc : Consecutive x) : Nonempty (Scale x) := by
  obtain ⟨d, hd, hr, he⟩ := hc
  choose r hlo hhi heq using hr
  refine ⟨⟨d, r, hd, hlo, hhi, heq, ?_⟩⟩
  intro t ht ht'
  obtain ⟨i, hi⟩ := he t ht ht'
  exact ⟨i, mul_right_cancel₀ hd.ne' ((heq i).symm.trans hi)⟩

theorem Scale.of_pos (X : Scale x) {i : Fin 9} (hi : 0 < x i) : x i = X.r i * X.d := by
  simpa [abs_of_pos hi] using X.eqn i

theorem Scale.of_neg (X : Scale x) {i : Fin 9} (hi : x i < 0) : -x i = X.r i * X.d := by
  simpa [abs_of_neg hi] using X.eqn i

theorem Scale.order (X : Scale x) (hx : ∀ i, 0 < x i) {i j : Fin 9} :
    X.r i < X.r j ↔ x i < x j := by
  rw [X.of_pos (hx i), X.of_pos (hx j)]
  exact (mul_lt_mul_iff_of_pos_right X.pos).symm

theorem Scale.min_one (X : Scale x) {i : Fin 9} (hi : ∀ j, |x i| ≤ |x j|) :
    X.r i = 1 := by
  obtain ⟨j, hj⟩ := X.onto 1 le_rfl (by decide)
  have h := hi j
  rw [X.eqn, X.eqn, hj] at h
  exact le_antisymm ((mul_le_mul_iff_of_pos_right X.pos).mp h) (X.lo i)

/-- No strict reversal of the two orders. -/
def Aligned (x y : Row) := ∀ i j, x i < x j → y i ≤ y j

theorem Aligned.symm (h : Aligned x y) : Aligned y x := by
  intro i j hy
  exact le_of_not_gt fun hx => hy.not_ge (h j i hx)

theorem Aligned.step (h : Aligned x y) {i j : Fin 9}
    (hi : 1 ≤ x i) (hj : x j ≤ 8)
    (onto : ∀ t : ℤ, 1 ≤ t → t ≤ 8 → ∃ k, x k = t)
    (hn : ∀ k, x k + y k ≤ x i + y i ∨ x j + y j ≤ x k + y k) :
    x j ≤ x i + 1 := by
  by_contra! hgap
  obtain ⟨k, hk⟩ := onto (x i + 1) (by omega) (by omega)
  have h₁ := h i k (by omega)
  have h₂ := h k j (by omega)
  have := hn k
  omega

/-- Two aligned lists covering all eight ranks share a signed triple.

The coordinate sums range from 2 to 16. If a sum from 4 through 16 is
missing, a consecutive pair straddling it must rise by one in both lists.
Together with a common minimum this gives a triple of distinct indices. -/
theorem aligned_triple (X : Scale x) (Y : Scale y) (h : Aligned X.r Y.r) :
    ∃ m i j, m ≠ i ∧ m ≠ j ∧ i ≠ j ∧
      X.r m + X.r i = X.r j ∧ Y.r m + Y.r i = Y.r j := by
  have hmin : ∃ m, X.r m = 1 ∧ Y.r m = 1 := by
    obtain ⟨i, hi⟩ := X.onto 1 le_rfl (by decide)
    obtain ⟨j, hj⟩ := Y.onto 1 le_rfl (by decide)
    rcases (X.lo j).eq_or_lt with he|hlt
    · exact ⟨j, he.symm, hj⟩
    · have := h i j (by omega)
      exact ⟨i, hi, le_antisymm (by omega) (Y.lo i)⟩
  have hmax : ∃ n, X.r n = 8 ∧ Y.r n = 8 := by
    obtain ⟨i, hi⟩ := X.onto 8 (by decide) le_rfl
    obtain ⟨j, hj⟩ := Y.onto 8 (by decide) le_rfl
    rcases (X.hi j).eq_or_lt with he|hlt
    · exact ⟨j, he, hj⟩
    · have := h j i (by omega)
      exact ⟨i, hi, le_antisymm (Y.hi i) (by omega)⟩
  obtain ⟨m, hm, hm'⟩ := hmin
  obtain ⟨n, hn, hn'⟩ := hmax
  let key : Fin 9 → ℤ := fun i => X.r i + Y.r i
  by_contra hbad
  have hsub : Finset.Icc (4 : ℤ) 16 ⊆ Finset.univ.image key := by
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
    by_contra hmiss
    have hne (k : Fin 9) : key k ≠ t := by
      intro hk
      exact hmiss (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    let left := Finset.univ.filter fun a => key a < t
    let right := Finset.univ.filter fun a => t ≤ key a
    have gl : left.Nonempty := by
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [key]; omega⟩⟩
    have gr : right.Nonempty := by
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [key]; omega⟩⟩
    obtain ⟨i, hi, hi'⟩ := left.exists_max_image key gl
    obtain ⟨j, hj, hj'⟩ := right.exists_min_image key gr
    have hlt : key i < t := (Finset.mem_filter.mp hi).2
    have hgt : t < key j := lt_of_le_of_ne (Finset.mem_filter.mp hj).2 (hne j).symm
    have hgap (k : Fin 9) : key k ≤ key i ∨ key j ≤ key k := by
      rcases lt_or_ge (key k) t with hk|hk
      · exact Or.inl (hi' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
      · exact Or.inr (hj' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
    have dx := h.step (X.lo i) (X.hi j) X.onto hgap
    have dy := h.symm.step (Y.lo i) (Y.hi j) Y.onto (by
      intro k
      simpa only [key, add_comm] using hgap k)
    have km : key m = 2 := by simp [key, hm, hm']
    have ki : key i = X.r i + Y.r i := rfl
    have kj : key j = X.r j + Y.r j := rfl
    apply hbad
    exact ⟨m, i, j, fun e => (show key m ≠ key i by omega) (congrArg key e),
      fun e => (show key m ≠ key j by omega) (congrArg key e),
      fun e => (show key i ≠ key j by omega) (congrArg key e), by omega, by omega⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Int.card_Icc, Finset.card_univ, Fintype.card_fin] at hcard
  omega


theorem Frame.no_sum (h : Frame x y) {i j k : Fin 9}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : x i + x j = x k) (hy : y i + y j = y k) : False := by
  apply h.triple i j k hij hik hjk 1 1 (-1) (by decide) (by decide) (by decide)
  · omega
  · omega

theorem merge_of_eq {i j : Fin 9} (hx : ∀ k, x k ≠ 0)
    (hij : i ≠ j) (heq : |x i| = |x j|) : Merge x :=
  ⟨hx, fun h => hij (h heq)⟩

def reversals (x y : Row) : Finset (Fin 9 × Fin 9) :=
  Finset.univ.filter fun p => x p.1 < x p.2 ∧ y p.2 < y p.1

theorem reversal_drop {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    {i j : Fin 9} (hx : x i < x j) (hy : y j < y i)
    (heq : lin x y a b i = lin x y a b j) :
    (reversals x (lin x y a b)).card < (reversals x y).card := by
  have hs : reversals x (lin x y a b) ⊆ reversals x y := by
    intro p hp
    obtain ⟨hp', h₁, h₂⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hp', h₁, ?_⟩
    apply lt_of_not_ge
    intro hg
    exact (not_lt_of_ge (add_le_add (mul_le_mul_of_nonneg_left h₁.le ha.le)
      (mul_le_mul_of_nonneg_left hg hb.le))) h₂
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset hs).mpr ⟨(i, j), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩
  · intro hp
    exact heq.not_gt (Finset.mem_filter.mp hp).2.2

/-- Two independent repeated vectors cannot have all coordinates positive.
Interpolate an inversion by integer coefficients and count strict reversals
instead of taking consecutive crossings in a real parameter interval. -/
theorem Frame.no_positive (h : Frame x y) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (mx : Merge x) (my : Merge y) : False := by
  suffices H : ∀ n : ℕ, ∀ z, Frame x z → (∀ i, 0 < z i) → Merge z →
      (reversals x z).card = n → False from H _ y h hy my rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hf hz mz hn
    by_cases hr : ∃ i j, x i < x j ∧ z j < z i
    · obtain ⟨i, j, hi, hj⟩ := hr
      let a := z i - z j
      let b := x j - x i
      have ha : 0 < a := sub_pos.mpr hj
      have hb : 0 < b := sub_pos.mpr hi
      have heq : lin x z a b i = lin x z a b j := by
        unfold lin a b
        ring
      have hlt : (reversals x (lin x z a b)).card < n := by
        rw [← hn]
        exact reversal_drop ha hb hi hj heq
      have hp (k) : 0 < lin x z a b k := add_pos (mul_pos ha (hx k)) (mul_pos hb (hz k))
      have hf' : Frame x (lin x z a b) := by
        simpa using hf.rebase 1 0 a b (by simpa using hb.ne')
      have hm : Merge (lin x z a b) :=
        merge_of_eq (fun k => (hp k).ne') (fun e => hi.ne (congrArg x e))
          (congrArg (fun w : ℤ => |w|) heq)
      exact ih _ hlt _ hf' hp hm rfl
    · obtain ⟨X⟩ := scale_of (hf.left mx)
      obtain ⟨Z⟩ := scale_of (hf.right mz)
      have hal : Aligned X.r Z.r := by
        intro i j hij
        exact le_of_not_gt fun g => hr ⟨i, j, (X.order hx).mp hij, (Z.order hz).mp g⟩
      obtain ⟨i, j, k, hij, hik, hjk, he, he'⟩ := aligned_triple X Z hal
      apply hf.no_sum hij hik hjk
      · rw [X.of_pos (hx i), X.of_pos (hx j), X.of_pos (hx k), ← add_mul, he]
      · rw [Z.of_pos (hz i), Z.of_pos (hz j), Z.of_pos (hz k), ← add_mul, he']

def Agree (x y : Row) := ∀ i, (0 < x i ∧ 0 < y i) ∨ (x i < 0 ∧ y i < 0)

theorem merge_signed {s : Row} (hs : ∀ i, |s i| = 1) (hm : Merge x) :
    Merge (signed s x) := by
  have he (i) : |signed s x i| = |x i| := by rw [signed, abs_mul, hs, one_mul]
  constructor
  · intro i hi
    exact hm.1 i (abs_eq_zero.mp ((he i).symm.trans (by rw [hi, abs_zero])))
  · intro h
    apply hm.2
    intro i j hij
    apply h
    simpa only [he] using hij

theorem Frame.no_agree (h : Frame x y) (ha : Agree x y) (mx : Merge x) (my : Merge y) :
    False := by
  let s : Row := fun i => if x i < 0 then -1 else 1
  have hs (i) : |s i| = 1 := by dsimp [s]; split <;> decide
  apply (h.sign s hs).no_positive _ _ (merge_signed hs mx) (merge_signed hs my)
  · intro i
    have := ha i
    dsimp [signed, s]
    split <;> omega
  · intro i
    have := ha i
    dsimp [signed, s]
    split <;> omega


/-- The first time on one side of a zero of coordinate k at which its
magnitude meets the lower envelope of the coordinates not vanishing there.
The two positive coefficients are a homogeneous parameter. -/
structure Hit (x y : Row) (k : Fin 9) (a b : ℤ) : Prop where
  pa : 0 < a
  pb : 0 < b
  cover : ∀ i, 0 < x i → b * |y k| ≤ lin x y a b i
  touch : ∃ j, 0 < x j ∧ lin x y a b j = b * |y k|

variable {k l : Fin 9} {a b c d : ℤ}

/-- The coordinate l is constant along the affine parameter. In particular
the maximum slope used here is strictly positive. -/
theorem hit_exists (hk : y k ≠ 0) (hl : 0 < x l) (hz : y l = 0) :
    ∃ a b, Hit x y k a b := by
  let s := Finset.univ.filter fun i => 0 < x i
  have hs : s.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  let slope (i : Fin 9) : ℚ := ((|y k| - y i : ℤ) : ℚ) / (x i : ℚ)
  obtain ⟨j, hj', hmax⟩ := s.exists_max_image slope hs
  have hj : 0 < x j := (Finset.mem_filter.mp hj').2
  have hir (i : Fin 9) (hi : 0 < x i) :
      (|y k| - y i) * x j ≤ (|y k| - y j) * x i := by
    have hh := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hi' : 0 < (x i : ℚ) := by exact_mod_cast hi
    have hj'' : 0 < (x j : ℚ) := by exact_mod_cast hj
    have hq := (div_le_div_iff₀ hi' hj'').mp hh
    exact_mod_cast hq
  have hpos : 0 < (|y k| - y l) * x j := by
    rw [hz, sub_zero]
    exact mul_pos (abs_pos.mpr hk) hj
  refine ⟨|y k| - y j, x j,
    pos_of_mul_pos_left (hpos.trans_le (hir l hl)) hl.le, hj, ?_, ?_⟩
  · intro i hi
    calc
      x j * |y k| = (|y k| - y i) * x j + x j * y i := by ring
      _ ≤ (|y k| - y j) * x i + x j * y i := add_le_add (hir i hi) le_rfl
  · exact ⟨j, hj, by unfold lin; ring⟩

theorem Hit.pos (p : Hit x y k a b) (hk : y k ≠ 0) {i} (hi : 0 < x i) :
    0 < lin x y a b i :=
  (mul_pos p.pb (abs_pos.mpr hk)).trans_le (p.cover i hi)

theorem Hit.at_zero (p : Hit x y k a b) {i} (hi : x i = 0) :
    |lin x y a b i| = b * |y i| := by
  simp only [lin, hi, mul_zero, zero_add, abs_mul, abs_of_pos p.pb]

theorem Hit.merge (p : Hit x y k a b) (hf : Frame x y)
    (hx : ∀ i, 0 ≤ x i) (hk : x k = 0) : Merge (lin x y a b) := by
  obtain ⟨j, hj, he⟩ := p.touch
  have hyk := hf.nz k hk
  have hne (i) : lin x y a b i ≠ 0 := by
    rcases (hx i).eq_or_lt with hi|hi
    · simpa only [lin, hi.symm, mul_zero, zero_add] using
        mul_ne_zero p.pb.ne' (hf.nz i hi.symm)
    · exact (p.pos hyk hi).ne'
  have hkj : k ≠ j := fun e => hj.ne' ((congrArg x e).symm.trans hk)
  exact merge_of_eq hne hkj (by rw [p.at_zero hk, abs_of_pos (p.pos hyk hj), he])

theorem Hit.compare {i} (p : Hit x y k a b) (q : Hit x y i c d)
    (hdet : a * d = b * c) : |y i| ≤ |y k| := by
  obtain ⟨j, hj, he⟩ := p.touch
  have hz : b * lin x y c d j = d * lin x y a b j := by
    calc
      _ = b * c * x j + b * d * y j := by unfold lin; ring
      _ = a * d * x j + b * d * y j := by rw [hdet]
      _ = _ := by unfold lin; ring
  apply (mul_le_mul_iff_of_pos_left (mul_pos p.pb q.pb)).mp
  calc
    b * d * |y i| = b * (d * |y i|) := by ring
    _ ≤ b * lin x y c d j := mul_le_mul_of_nonneg_left (q.cover j hj) p.pb.le
    _ = d * lin x y a b j := hz
    _ = b * d * |y k| := by rw [he]; ring

/-- If two coordinates vanished together, their contacts on the positive
side would have to agree. A common contact forces equal slopes there. -/
theorem Frame.only_zero (h : Frame x y) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, x i = 0 → 0 < y i) (hk : x k = 0) (hl : 0 < x l) (hz : y l = 0)
    (i : Fin 9) (hi : x i = 0) : i = k := by
  obtain ⟨a, b, p⟩ := hit_exists (h.nz k hk) hl hz
  obtain ⟨c, d, q⟩ := hit_exists (h.nz i hi) hl hz
  have hdet : a * d = b * c := by
    by_contra hne
    apply (h.rebase a b c d (sub_ne_zero.mpr hne)).no_positive _ _
      (p.merge h hx hk) (q.merge h hx hi)
    · intro j
      rcases (hx j).eq_or_lt with hj|hj
      · simpa only [lin, hj.symm, mul_zero, zero_add] using mul_pos p.pb (hy j hj.symm)
      · exact p.pos (h.nz k hk) hj
    · intro j
      rcases (hx j).eq_or_lt with hj|hj
      · simpa only [lin, hj.symm, mul_zero, zero_add] using mul_pos q.pb (hy j hj.symm)
      · exact q.pos (h.nz i hi) hj
  have hab : |y i| = |y k| :=
    le_antisymm (p.compare q hdet) (q.compare p (by rw [mul_comm c, mul_comm d]; exact hdet.symm))
  rw [abs_of_pos (hy i hi), abs_of_pos (hy k hk)] at hab
  by_contra hne
  exact h.pair i k hne 1 (-1) (by decide) (by decide) (by omega) (by omega)


/-- A repeated minimum involving k, with positive values away from k. -/
structure Boundary (x : Row) (k : Fin 9) : Prop where
  nk : x k ≠ 0
  pos : ∀ i, i ≠ k → 0 < x i
  small : ∀ i, |x k| ≤ |x i|
  tie : ∃ j, j ≠ k ∧ |x j| = |x k|

theorem Hit.boundary (p : Hit x y k a b) (hk : x k = 0) (hy : y k ≠ 0)
    (hx : ∀ i, i ≠ k → 0 < x i) : Boundary (lin x y a b) k where
  nk := by simpa only [lin, hk, mul_zero, zero_add] using mul_ne_zero p.pb.ne' hy
  pos i hi := p.pos hy (hx i hi)
  small i := by
    by_cases hi : i = k
    · exact le_of_eq (by rw [hi])
    · rw [p.at_zero hk, abs_of_pos (p.pos hy (hx i hi))]
      exact p.cover i (hx i hi)
  tie := by
    obtain ⟨j, hj, he⟩ := p.touch
    have hjk : j ≠ k := fun e => hj.ne' ((congrArg x e).trans hk)
    exact ⟨j, hjk, by rw [p.at_zero hk, abs_of_pos (p.pos hy hj), he]⟩

theorem Boundary.merge (hx : Boundary x k) : Merge x := by
  obtain ⟨j, hj, he⟩ := hx.tie
  apply merge_of_eq _ hj he
  intro i
  by_cases hi : i = k
  · exact hi.symm ▸ hx.nk
  · exact (hx.pos i hi).ne'

theorem Boundary.onto (hx : Boundary x k) (X : Scale x)
    (t : ℤ) (ht : 1 ≤ t) (ht' : t ≤ 8) : ∃ i, i ≠ k ∧ X.r i = t := by
  obtain ⟨i, hi⟩ := X.onto t ht ht'
  by_cases he : i = k
  · subst i
    obtain ⟨j, hj, hj'⟩ := hx.tie
    rw [X.eqn, X.eqn, hi] at hj'
    exact ⟨j, hj, mul_right_cancel₀ X.pos.ne' hj'⟩
  · exact ⟨i, he, hi⟩

/-- Removing the repeated minimum leaves each of the eight ranks exactly once. -/
theorem Boundary.inj (hx : Boundary x k) (X : Scale x) {i j : Fin 9}
    (hi : i ≠ k) (hj : j ≠ k) (he : X.r i = X.r j) : i = j := by
  let s := Finset.univ.erase k
  have hsub : Finset.Icc (1 : ℤ) 8 ⊆ s.image X.r := by
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
    obtain ⟨a, ha, heq⟩ := hx.onto X t ht₁ ht₂
    exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, heq⟩
  have hs : s.card = 8 := by simp [s]
  have hc : (s.image X.r).card = s.card := by
    apply le_antisymm Finset.card_image_le
    have h := Finset.card_le_card hsub
    rw [Int.card_Icc] at h
    omega
  exact Finset.card_image_iff.mp hc (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) he

/-- A repeat of any two outside coordinates along the positive segment
between opposing boundary vectors has to occur at the zero of k. -/
theorem Frame.crossing (h : Frame x y) (px : Boundary x k) (py : Boundary y k)
    (hx : 0 < x k) (hy : y k < 0) (ha : 0 < a) (hb : 0 < b)
    {i j : Fin 9} (hij : i ≠ j)
    (he : lin x y a b i = lin x y a b j) : lin x y a b k = 0 := by
  have hp (r) (hr : r ≠ k) : 0 < lin x y a b r :=
    add_pos (mul_pos ha (px.pos r hr)) (mul_pos hb (py.pos r hr))
  by_contra hn
  have hm : Merge (lin x y a b) := by
    apply merge_of_eq _ hij (congrArg (fun n : ℤ => |n|) he)
    intro r
    by_cases hr : r = k
    · exact hr.symm ▸ hn
    · exact (hp r hr).ne'
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hf : Frame y (lin x y a b) := by
      simpa using h.rebase 0 1 a b (by simpa using ha.ne')
    apply hf.no_agree _ py.merge hm
    intro r
    by_cases hr : r = k
    · subst r
      exact Or.inr ⟨hy, hneg⟩
    · exact Or.inl ⟨py.pos r hr, hp r hr⟩
  · have hf : Frame x (lin x y a b) := by
      simpa using h.rebase 1 0 a b (by simpa using hb.ne')
    apply hf.no_agree _ px.merge hm
    intro r
    by_cases hr : r = k
    · subst r
      exact Or.inl ⟨hx, hpos⟩
    · exact Or.inl ⟨px.pos r hr, hp r hr⟩

/-- Descending at an adjacent pair of ranks would give a common
three-term relation involving k. -/
theorem Frame.rise (h : Frame x y) (px : Boundary x k) (py : Boundary y k)
    (hx : 0 < x k) (hy : y k < 0) (X : Scale x) (Y : Scale y)
    {i j : Fin 9} (hi : i ≠ k) (hj : j ≠ k)
    (hstep : X.r i + 1 = X.r j) : Y.r i < Y.r j := by
  have hij : i ≠ j := fun e => (show X.r i ≠ X.r j by omega) (congrArg X.r e)
  have he : x i + x k = x j := by
    rw [X.of_pos (px.pos i hi), X.of_pos hx, X.of_pos (px.pos j hj),
      ← add_mul, X.min_one px.small, hstep]
  have hne : Y.r i ≠ Y.r j := fun heq => hij (py.inj Y hi hj heq)
  apply lt_of_not_ge
  intro hg
  have hlt : Y.r j < Y.r i := lt_of_le_of_ne hg (Ne.symm hne)
  have hxy : y j < y i := by
    rw [Y.of_pos (py.pos j hj), Y.of_pos (py.pos i hi)]
    exact mul_lt_mul_of_pos_right hlt Y.pos
  have hw : lin x y (y i - y j) (x k) i = lin x y (y i - y j) (x k) j := by
    unfold lin
    rw [← he]
    ring
  have hzero := h.crossing px py hx hy (sub_pos.mpr hxy) hx hij hw
  have hf : (y i + y k - y j) * x k = 0 := by
    calc
      _ = lin x y (y i - y j) (x k) k := by unfold lin; ring
      _ = 0 := hzero
  have := (mul_eq_zero.mp hf).resolve_right hx.ne'
  exact h.no_sum hi hij hj.symm he (by omega)


/-- The eight outside ranks would give an increasing permutation, so both
lists must exhibit the same relation on ranks 1, 2, and 3. -/
theorem Frame.opposed (h : Frame x y) (px : Boundary x k) (py : Boundary y k)
    (hx : 0 < x k) (hy : y k < 0) : False := by
  obtain ⟨X⟩ := scale_of (h.left px.merge)
  obtain ⟨Y⟩ := scale_of (h.right py.merge)
  obtain ⟨i₁, h₁, e₁⟩ := px.onto X 1 (by decide) (by decide)
  obtain ⟨i₂, h₂, e₂⟩ := px.onto X 2 (by decide) (by decide)
  obtain ⟨i₃, h₃, e₃⟩ := px.onto X 3 (by decide) (by decide)
  obtain ⟨i₄, h₄, e₄⟩ := px.onto X 4 (by decide) (by decide)
  obtain ⟨i₅, h₅, e₅⟩ := px.onto X 5 (by decide) (by decide)
  obtain ⟨i₆, h₆, e₆⟩ := px.onto X 6 (by decide) (by decide)
  obtain ⟨i₇, h₇, e₇⟩ := px.onto X 7 (by decide) (by decide)
  obtain ⟨i₈, h₈, e₈⟩ := px.onto X 8 (by decide) (by decide)
  have step := @Frame.rise x y k h px py hx hy X Y
  have h₁₂ := step h₁ h₂ (by omega)
  have h₂₃ := step h₂ h₃ (by omega)
  have h₃₄ := step h₃ h₄ (by omega)
  have h₄₅ := step h₄ h₅ (by omega)
  have h₅₆ := step h₅ h₆ (by omega)
  have h₆₇ := step h₆ h₇ (by omega)
  have h₇₈ := step h₇ h₈ (by omega)
  have hlow := Y.lo i₁
  have hhigh := Y.hi i₈
  have hy' : Y.r i₁ + Y.r i₂ = Y.r i₃ := by omega
  have hn₁₂ : i₁ ≠ i₂ := fun e => h₁₂.ne (congrArg Y.r e)
  have hn₁₃ : i₁ ≠ i₃ := fun e => (h₁₂.trans h₂₃).ne (congrArg Y.r e)
  have hn₂₃ : i₂ ≠ i₃ := fun e => h₂₃.ne (congrArg Y.r e)
  apply h.no_sum hn₁₂ hn₁₃ hn₂₃
  · rw [X.of_pos (px.pos i₁ h₁), X.of_pos (px.pos i₂ h₂), X.of_pos (px.pos i₃ h₃),
      ← add_mul, e₁, e₂, e₃]
    ring
  · rw [Y.of_pos (py.pos i₁ h₁), Y.of_pos (py.pos i₂ h₂), Y.of_pos (py.pos i₃ h₃),
      ← add_mul, hy']

theorem Frame.oriented (h : Frame x y) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, x i = 0 → 0 < y i) (hk : x k = 0) (hl : 0 < x l) (hz : y l = 0) :
    False := by
  have hk' := hy k hk
  have hp (i) (hi : i ≠ k) : 0 < x i :=
    lt_of_le_of_ne (hx i) (fun e => hi (h.only_zero hx hy hk hl hz i e.symm))
  have hn : (-y) k < 0 := neg_neg_of_pos hk'
  have hzl : (-y) l = 0 := by simp [hz]
  obtain ⟨a, b, p⟩ := hit_exists hk'.ne' hl hz
  obtain ⟨c, d, q⟩ := hit_exists hn.ne hl hzl
  have hdet : a * (-d) - b * c ≠ 0 :=
    (sub_neg.mpr ((mul_neg_of_pos_of_neg p.pa (neg_neg_of_pos q.pb)).trans
      (mul_pos p.pb q.pa))).ne
  have heq : lin x y c (-d) = lin x (-y) c d := by
    funext i
    simp [lin]
  have hf := h.rebase a b c (-d) hdet
  rw [heq] at hf
  apply hf.opposed (p.boundary hk hk'.ne' hp) (q.boundary hk hn.ne hp)
  · simpa only [lin, hk, mul_zero, zero_add] using mul_pos p.pb hk'
  · simpa only [lin, hk, mul_zero, zero_add] using mul_neg_of_pos_of_neg q.pb hn

/-- Arrange that vectors approaching the chosen zero from the positive
side have positive entries. Only simultaneous changes of signs are used. -/
theorem Frame.at_zero (h : Frame x y) (hk : x k = 0) (hl : x l ≠ 0) (hz : y l = 0) :
    False := by
  let s : Row := fun i => if x i < 0 ∨ (x i = 0 ∧ y i < 0) then -1 else 1
  have hs (i) : |s i| = 1 := by dsimp [s]; split <;> decide
  apply (h.sign s hs).oriented (k := k) (l := l)
  · intro i
    dsimp [signed, s]
    split <;> omega
  · intro i
    have hi := h.nz i
    dsimp [signed, s]
    split <;> omega
  · simp [signed, hk]
  · dsimp [signed, s]
    split <;> omega
  · simp [signed, hz]

end MergeNine

open MergeNine in
/-- A nondegenerate integer plane through v contains an integral combination
with a repeated magnitude, no zero, and nonconsecutive magnitude set. -/
theorem merge_nine (v z : Fin 9 → ℤ) (hv : Separated v) (ht : NoTriple v)
    (hz : Independent v z) :
    ∃ a b : ℤ, Merge (fun i => a * v i + b * z i) ∧
      ¬ Consecutive (fun i => a * v i + b * z i) := by
  by_contra hbad
  have hf : Frame v z := by
    apply frame_of hv ht
    intro a b hm
    by_contra hc
    exact hbad ⟨a, b, hm, hc⟩
  obtain ⟨k, l, hkl⟩ := hz
  have hdet : z k * (-v l) - (-v k) * z l ≠ 0 := by
    rw [show z k * (-v l) - (-v k) * z l = v k * z l - v l * z k by ring]
    exact sub_ne_zero.mpr hkl
  apply (hf.rebase (z k) (-v k) (z l) (-v l) hdet).at_zero (k := k) (l := l)
  · unfold lin; ring
  · unfold lin
    rw [show z k * v l + -v k * z l = v l * z k - v k * z l by ring]
    exact sub_ne_zero.mpr hkl.symm
  · unfold lin; ring

end Nine

