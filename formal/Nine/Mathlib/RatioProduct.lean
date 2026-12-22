import Nine.Mathlib.ProductOrder
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! Transferring bounds on initial sums to the sorted entries. -/

namespace Nine

open Finset

/-- A set with no missing immediate predecessor contains the initial segment
of its own cardinality. -/
private theorem ratio_initial {d : ℕ} (T : Finset (Fin d)) (ht : T.card ≤ d)
    (h : ¬ ∃ i j : Fin d, i.val + 1 = j.val ∧ i ∉ T ∧ j ∈ T) :
    univ.map (Fin.castLEEmb ht) ⊆ T := by
  intro i hi
  have hi' : i.val < T.card := by
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    exact a.isLt
  by_contra hmiss
  have hsub : T ⊆ Iio i := by
    intro j hj
    apply mem_Iio.mpr
    by_contra! hle
    apply hmiss
    refine Nat.decreasingInduction
      (motive := fun n hn => (⟨n, lt_of_le_of_lt hn j.isLt⟩ : Fin d) ∈ T)
      ?_ hj (show i.val ≤ j.val from hle)
    intro n hn hsucc
    by_contra hpred
    exact h ⟨⟨n, lt_trans hn j.isLt⟩, ⟨n+1, lt_of_le_of_lt hn j.isLt⟩,
      rfl, hpred, hsucc⟩
  have hc := card_le_card hsub
  rw [Fin.card_Iio] at hc
  exact (not_lt_of_ge hc) hi'

/-- Fill a gap immediately before a member of the set. The sum grows
by at most a factor of 7/3, while the proposed lower bound grows by at
least that factor. -/
private theorem ratio_subset_sum {d : ℕ} (l : Fin d → ℝ) (s : ℕ → ℝ)
    (hp : ∀ i, 0 < l i)
    (hstep : ∀ i < d, 7 * s i ≤ 3 * s (i+1))
    (hadj : ∀ i j : Fin d, i.val+1 = j.val → 3 * l i ≤ 4 * l j)
    (hlow : ∀ r, ∀ hr : r ≤ d, s r ≤ ∑ i : Fin r, l (Fin.castLE hr i))
    (T : Finset (Fin d)) : s T.card ≤ ∑ i ∈ T, l i := by
  have hcard (U : Finset (Fin d)) : U.card ≤ d := by
    simpa using U.card_le_univ
  refine strongDownwardInductionOn (p := fun U => s U.card ≤ ∑ i ∈ U, l i)
    T ?_ (hcard T)
  intro U ih hu
  by_cases h : ∃ i j : Fin d, i.val + 1 = j.val ∧ i ∉ U ∧ j ∈ U
  · obtain ⟨i, j, hij, hi, hj⟩ := h
    have hsize := hcard (insert i U)
    have hbig := ih hsize (ssubset_insert hi)
    rw [card_insert_of_notMem hi, sum_insert hi] at hbig
    rw [card_insert_of_notMem hi] at hsize
    have hj' := single_le_sum (f := l) (fun k _ => (hp k).le) hj
    linarith only [hstep U.card hsize, hadj i j hij, hbig, hj']
  · have hsum := sum_le_sum_of_subset_of_nonneg (f := l)
      (ratio_initial U hu h) (fun i _ _ => (hp i).le)
    rw [sum_map] at hsum
    exact (hlow U.card hu).trans hsum

/-- Initial sums growing at the specified rate bound the product, even
when adjacent entries of the unsorted sequence can decrease by 1/4. -/
theorem ratio_product {d : ℕ} (l : Fin d → ℝ) (s : ℕ → ℝ)
    (h0 : s 0 = 0) (hp : ∀ i, 0 < l i)
    (ha : ∀ i < d, s i < s (i+1))
    (hstep : ∀ i < d, 7 * s i ≤ 3 * s (i+1))
    (hadj : ∀ i j : Fin d, i.val+1 = j.val → 3 * l i ≤ 4 * l j)
    (hlow : ∀ r, ∀ hr : r ≤ d, s r ≤ ∑ i : Fin r, l (Fin.castLE hr i)) :
    (∏ i ∈ Finset.range d, (s (i+1) - s i)) ≤ ∏ i, l i := by
  let b : ℕ → ℝ := fun i => if h : i < d then l (Tuple.sort l ⟨i,h⟩) else 0
  have hb (i : Fin d) : b i.val = l (Tuple.sort l i) := by
    simp [b, i.isLt]
  have hbprod : (∏ i ∈ range d, b i) = ∏ i, l i := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp_rw [hb]
    exact Equiv.prod_comp (Tuple.sort l) l
  rw [← hbprod]
  apply product_of_partial_sums
  · exact fun i hi => sub_pos.mpr (ha i hi)
  · intro i hi
    rw [show b i = _ from hb ⟨i,hi⟩]
    exact hp _
  · intro i j hij hj
    have hi := lt_trans hij hj
    rw [show b i = _ from hb ⟨i,hi⟩, show b j = _ from hb ⟨j,hj⟩]
    exact Tuple.monotone_sort l (show (⟨i,hi⟩ : Fin d) ≤ ⟨j,hj⟩ from hij.le)
  · intro r hr
    rw [sum_range_sub, h0, sub_zero, ← Fin.sum_univ_eq_sum_range]
    let e := (Fin.castLEEmb hr).trans (Tuple.sort l).toEmbedding
    have h := ratio_subset_sum l s hp hstep hadj hlow (univ.map e)
    rw [card_map, card_fin, sum_map] at h
    apply h.trans
    exact le_of_eq (sum_congr rfl fun i _ => (hb (Fin.castLE hr i)).symm)

end Nine
